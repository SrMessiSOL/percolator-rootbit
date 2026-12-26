"""Locate the compiler outside this repository. No package installation or network access."""
import base64
from hashlib import sha256
import json
import os
from pathlib import Path
import sys
import zlib

ROOT = Path(__file__).resolve().parents[1]


def use_rootbit():
    root = Path(os.environ.get("ROOTBIT_HOME", ROOT.parent / "rootbit")).resolve()
    path = root / "rb" / "dispatch.py"
    if not path.is_file():
        raise SystemExit("Set ROOTBIT_HOME to the pinned Rootbit checkout (see README.md)")
    sys.path.insert(0, str(root))
    from rb import dispatch
    if Path(dispatch.__file__).resolve() != path:
        raise RuntimeError("unexpected Rootbit installation")


def snapshot(name):
    rows = json.loads((ROOT / "fixtures" / "v16.json").read_text())
    digest, packed = rows[name]
    data = zlib.decompress(base64.b64decode(packed, validate=True))
    if sha256(data).hexdigest() != digest:
        raise ValueError("wrong synthetic fixture digest")
    return data
