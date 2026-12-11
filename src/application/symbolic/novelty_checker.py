from __future__ import annotations

import hashlib
import json
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from dataclasses import asdict, dataclass
from pathlib import Path

ARXIV_API = "https://export.arxiv.org/api/query"
OPENALEX_API = "https://api.openalex.org/works"
USER_AGENT = "LeanConjecturer-NoveltyChecker/0.1 (mailto:research@example.org)"


@dataclass
class PaperHit:
    source: str
    title: str
    year: str
    url: str
    citations: int | None
    abstract_snippet: str


@dataclass
class NoveltyReport:
    query_terms: list[str]
    arxiv_total: int | None
    openalex_total: int | None
    signal: str
    top_hits: list[PaperHit]
    arxiv_error: str | None = None
    openalex_error: str | None = None


class NoveltyChecker:
    """
    Zero-dependency literature novelty checker using free arXiv + OpenAlex APIs.
    Accepts 2+ concept groups (each group may contain comma-separated synonyms)
    and checks cross-concept co-occurrence in the mathematical literature.
    """

    def __init__(self, cache_dir: Path | None = None, timeout: int = 20) -> None:
        self.cache_dir = cache_dir or Path("data/novelty_cache")
        self.timeout = timeout

    def _http_get(self, url: str) -> str:
        req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        with urllib.request.urlopen(req, timeout=self.timeout) as resp:
            return resp.read().decode("utf-8", errors="ignore")

    def _search_arxiv(self, term_groups: list[list[str]], max_results: int = 5) -> tuple[int, list[PaperHit]]:
        # Build arXiv boolean query: (all:"t1" OR all:"t2") AND (all:"t3" OR all:"t4")
        group_clauses = []
        for grp in term_groups:
            or_part = " OR ".join(f'all:"{t}"' for t in grp)
            group_clauses.append(f"({or_part})")
        search_query = " AND ".join(group_clauses)

        params = urllib.parse.urlencode(
            {
                "search_query": search_query,
                "start": 0,
                "max_results": max_results,
                "sortBy": "relevance",
            }
        )
        raw_xml = self._http_get(f"{ARXIV_API}?{params}")
        root = ET.fromstring(raw_xml)
        ns = {
            "atom": "http://www.w3.org/2005/Atom",
            "opensearch": "http://a9.com/-/spec/opensearch/1.1/",
        }
        total_el = root.find("opensearch:totalResults", ns)
        total = int(total_el.text) if total_el is not None and total_el.text else 0

        hits: list[PaperHit] = []
        for entry in root.findall("atom:entry", ns):
            title = " ".join((entry.findtext("atom:title", "", ns) or "").split())
            summary = " ".join((entry.findtext("atom:summary", "", ns) or "").split())
            pub = (entry.findtext("atom:published", "", ns) or "")[:4]
            link = entry.findtext("atom:id", "", ns) or ""
            hits.append(
                PaperHit(
                    source="arXiv",
                    title=title,
                    year=pub,
                    url=link,
                    citations=None,
                    abstract_snippet=summary[:240],
                )
            )
        return total, hits

    @staticmethod
    def _reconstruct_openalex_abstract(inv_idx: dict | None) -> str:
        if not inv_idx:
            return ""
        positions: list[tuple[int, str]] = []
        for word, idxs in inv_idx.items():
            for pos in idxs:
                if pos < 60:
                    positions.append((pos, word))
        positions.sort()
        return " ".join(w for _, w in positions)[:240]

    def _search_openalex(self, term_groups: list[list[str]], max_results: int = 5) -> tuple[int, list[PaperHit]]:
        # OpenAlex full-text / title+abstract search query using quotes + AND/OR
        group_clauses = []
        for grp in term_groups:
            or_part = " OR ".join(f'"{t}"' for t in grp)
            group_clauses.append(f"({or_part})" if len(grp) > 1 else or_part)
        search_str = " AND ".join(group_clauses)

        params = urllib.parse.urlencode(
            {
                "search": search_str,
                "per-page": max_results,
                "sort": "relevance_score:desc",
            }
        )
        raw_json = self._http_get(f"{OPENALEX_API}?{params}")
        data = json.loads(raw_json)
        total = int(data.get("meta", {}).get("count", 0))

        hits: list[PaperHit] = []
        for work in data.get("results", []):
            title = work.get("display_name") or ""
            year = str(work.get("publication_year") or "")
            url = work.get("doi") or work.get("id") or ""
            cites = work.get("cited_by_count")
            snippet = self._reconstruct_openalex_abstract(work.get("abstract_inverted_index"))
            hits.append(
                PaperHit(
                    source="OpenAlex",
                    title=title,
                    year=year,
                    url=url,
                    citations=int(cites) if cites is not None else None,
                    abstract_snippet=snippet,
                )
            )
        return total, hits

    def check(
        self,
        raw_groups: list[str],
        max_results: int = 5,
        use_cache: bool = True,
        openalex_only: bool = False,
    ) -> NoveltyReport:
        term_groups = [
            [t.strip() for t in grp.split(",") if t.strip()]
            for grp in raw_groups
            if grp.strip()
        ]
        if not term_groups:
            raise ValueError("Provide at least one search term group.")

        cache_key = hashlib.sha256(
            json.dumps({"groups": term_groups, "oa_only": openalex_only}, sort_keys=True).encode()
        ).hexdigest()[:16]
        cache_file = self.cache_dir / f"{cache_key}.json"
        if use_cache and cache_file.exists():
            cached = json.loads(cache_file.read_text(encoding="utf-8"))
            cached["top_hits"] = [PaperHit(**h) for h in cached["top_hits"]]
            return NoveltyReport(**cached)

        arxiv_total: int | None = None
        oa_total: int | None = None
        arxiv_hits: list[PaperHit] = []
        oa_hits: list[PaperHit] = []
        arxiv_error: str | None = None
        oa_error: str | None = None
        had_error = False

        if not openalex_only:
            try:
                arxiv_total, arxiv_hits = self._search_arxiv(term_groups, max_results=max_results)
            except Exception as exc:
                had_error = True
                arxiv_error = str(exc)
                arxiv_hits = [PaperHit("arXiv", f"[API error: {exc}]", "", "", None, "")]

        try:
            oa_total, oa_hits = self._search_openalex(term_groups, max_results=max_results)
        except Exception as exc:
            had_error = True
            oa_error = str(exc)
            oa_hits = [PaperHit("OpenAlex", f"[API error: {exc}]", "", "", None, "")]

        successful_totals = [t for t in (arxiv_total, oa_total) if t is not None]
        if not successful_totals:
            signal = "UNKNOWN (all literature APIs failed; manual/web verification required — DO NOT treat as 0 hits)"
        elif had_error and sum(successful_totals) == 0:
            signal = "UNKNOWN_PARTIAL (some literature APIs failed; verify remaining sources before claiming novelty)"
        else:
            combined_total = sum(successful_totals)
            if combined_total == 0:
                signal = "HIGH_NOVELTY_SIGNAL (0 co-occurring papers found)"
            elif combined_total <= 5:
                signal = "SPARSE_INTERSECTION (<=5 papers; worth close manual/LLM check)"
            elif combined_total <= 30:
                signal = "MODERATE_OVERLAP (check top hits for strengthening/variant)"
            else:
                signal = "WELL_STUDIED_INTERSECTION (likely known or well-explored area)"

        report = NoveltyReport(
            query_terms=[" OR ".join(g) for g in term_groups],
            arxiv_total=arxiv_total,
            openalex_total=oa_total,
            signal=signal,
            top_hits=arxiv_hits + oa_hits,
            arxiv_error=arxiv_error,
            openalex_error=oa_error,
        )

        if use_cache and not had_error:
            self.cache_dir.mkdir(parents=True, exist_ok=True)
            cache_file.write_text(json.dumps(asdict(report), ensure_ascii=False, indent=2), encoding="utf-8")

        return report
