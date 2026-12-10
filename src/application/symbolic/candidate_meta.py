from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

META_TEMPLATE = """{
  "title": "Short theorem title",
  "novelty_terms": [
    ["exact domain concept A", "strict synonym A"],
    ["exact domain concept B", "strict synonym B"]
  ]
}
(Rules: groups are AND-ed, items inside a group are OR-ed; use 2-3 specific multi-word phrases, never mix unrelated concepts in one group or use generic words like nonnegative/bound/series.)"""


GENERIC_SINGLE_TERMS = {
    "nonnegative", "positive", "negative", "bound", "bounds", "inequality",
    "equality", "convergence", "continuous", "smooth", "finite", "infinite",
    "series", "theorem", "lemma", "graph", "group", "ring", "field", "space",
    "function", "distribution", "probability", "polynomial", "matrix", "order",
}


def normalize_novelty_terms(raw: Any, max_groups: int = 3) -> list[str]:
    """Normalize novelty_terms into NoveltyChecker `--term` strings (comma-separated synonyms)."""
    if not isinstance(raw, list):
        raise ValueError("`novelty_terms` must be a JSON array of concept groups.")

    normalized: list[str] = []
    for item in raw:
        if isinstance(item, str):
            parts = [p.strip() for p in item.split(",") if p.strip()]
        elif isinstance(item, list):
            parts = [str(p).strip() for p in item if isinstance(p, (str, int, float)) and str(p).strip()]
        else:
            continue
        if len(parts) > 1:
            specific = [p for p in parts if p.lower() not in GENERIC_SINGLE_TERMS]
            if specific:
                parts = specific
        if parts:
            normalized.append(",".join(parts))

    return normalized[:max_groups]


def load_candidate_meta(meta_path: Path, min_groups: int = 2, max_groups: int = 3) -> tuple[list[str], dict[str, Any]]:
    """Load and validate candidate_meta.json, returning (term_groups, raw_metadata)."""
    if not meta_path.exists():
        raise FileNotFoundError(f"Metadata file not found: {meta_path}")

    try:
        data = json.loads(meta_path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        raise ValueError(f"Invalid JSON in {meta_path}: {exc}") from exc

    if not isinstance(data, dict):
        raise ValueError(f"{meta_path} must contain a JSON object.")

    raw_terms = data.get("novelty_terms")
    if raw_terms is None:
        raw_terms = data.get("terms")
    if raw_terms is None:
        raise ValueError(f"{meta_path} is missing required field `novelty_terms`.")

    terms = normalize_novelty_terms(raw_terms, max_groups=max_groups)
    if len(terms) < min_groups:
        raise ValueError(
            f"{meta_path} must specify at least {min_groups} non-empty concept groups in `novelty_terms` "
            f"(got {len(terms)})."
        )
    return terms, data


def extract_terms_from_prompt(prompt: str, max_groups: int = 3) -> list[str]:
    """Best-effort fallback parser for legacy handoff prompts without candidate_meta.json."""
    if not prompt:
        return []

    cli_terms = re.findall(r'--term\s+(?:"([^"]+)"|\'([^\']+)\')', prompt)
    extracted = [a or b for a, b in cli_terms if (a or b).strip()]
    if extracted:
        return normalize_novelty_terms(extracted, max_groups=max_groups)

    for block in re.findall(r"```(?:json)?\s*(\{.*?\})\s*```", prompt, flags=re.DOTALL):
        try:
            obj = json.loads(block)
        except json.JSONDecodeError:
            continue
        if isinstance(obj, dict):
            raw = obj.get("novelty_terms") or obj.get("terms")
            if isinstance(raw, list):
                terms = normalize_novelty_terms(raw, max_groups=max_groups)
                if terms:
                    return terms
    return []


def resolve_novelty_terms(
    meta_path: Path,
    prompt: str = "",
    min_groups: int = 2,
    max_groups: int = 3,
) -> tuple[list[str], str, str | None]:
    """
    Resolve novelty search terms, preferring structured candidate_meta.json and
    falling back to prompt parsing for in-flight legacy tasks.

    Returns (terms, source, error_message).
    """
    meta_error: str | None = None
    try:
        terms, _ = load_candidate_meta(meta_path, min_groups=min_groups, max_groups=max_groups)
        return terms, "candidate_meta.json", None
    except (FileNotFoundError, ValueError) as exc:
        meta_error = str(exc)

    fallback_terms = extract_terms_from_prompt(prompt, max_groups=max_groups)
    if len(fallback_terms) >= min_groups:
        return fallback_terms, "prompt_fallback", meta_error

    guidance = (
        f"{meta_error}\n"
        f"请将至少 {min_groups} 组英文查重关键词写入 {meta_path}，示例：\n{META_TEMPLATE}"
    )
    return [], "missing", guidance
