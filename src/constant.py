import os
from pathlib import Path

REPL_ROOT = Path("repl")
MATHLIB_ROOT = REPL_ROOT / ".lake" / "packages" / "mathlib"
DATA_ROOT = Path("data").absolute()

DEFAULT_OPENAI_API_KEY = os.getenv("OPENAI_API_KEY", "")
DEFAULT_LEAN_BIN = os.getenv(
    "LEAN_BIN",
    "/Users/zhaoc/Documents/Codex/2026-11-25/cha/work/lean-toolchain/lean-4.33.1-darwin_aarch64/bin/lean",
)
