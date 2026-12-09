import os
import shutil
from pathlib import Path

REPL_ROOT = Path("repl")
MATHLIB_ROOT = REPL_ROOT / ".lake" / "packages" / "mathlib"
DATA_ROOT = Path("data").absolute()

DEFAULT_OPENAI_API_KEY = os.getenv("OPENAI_API_KEY", "")
DEFAULT_LEAN_BIN = os.getenv(
    "LEAN_BIN",
    shutil.which("lean") or str(Path.home() / ".elan" / "bin" / "lean"),
)
