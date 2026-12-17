"""All mathematical inputs are local to this directory."""
from pathlib import Path
import json
import hashlib

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
OUT = HERE / "results"

def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def write(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    content = json.dumps(data, allow_nan=False, ensure_ascii=False, indent=2) + "\n"
    path.with_suffix(path.suffix + ".new").write_text(content, encoding="utf-8")
    path.with_suffix(path.suffix + ".new").replace(path)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()
