"""Native Rust decisions and metered VM outcomes for the V16 fee experiments."""

import argparse
import csv
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
ORIGINAL = "8c1d180ec7a0a37edb07069615e33e26659998452c0cbc0f4f4e9b22351bc961"
CONFIGS = (
    (10000, 10000, 9999, 1),
    (1000, 10000, 9990, 1),
    (2500, 10000, 9990, 5),
    (100000, 10000, 9999, 10),
    (1000, 5000, 4990, 5),
    (5000, 9000, 8990, 4),
    (1, 10000, 10000, 1),
    (11, 7500, 6500, 1),
)
