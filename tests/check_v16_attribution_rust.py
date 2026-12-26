"""Build a local instrumented Rust copy. Never edit the upstream checkout."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess

ENGINE = "143e68c4917ed0400a27b952f036a5677047cd84"
WRAPPER = "da64be639168b496833dd4c701607a94fcb06b6c"
DIGESTS = {
    "v16_program.rs": "66c4ebf0a96dbf9c69c74980848f0e2d1e72133b3b214fb909e3c836c335c3ab",
    "v16.rs": "4aba3804aad1014d5bb25f6940f57117ffd67483083c518f569c7e28aeee322a",
    "lib.rs": "16e44a19fcbcb412df1a6a08bf10703be2a42bb3966cd11f72a3083d14b2b597",
    "Cargo.lock": "b3653522690cbffb13629419a51a6ebab02a43a8e415b7a322fec20e72a987bc",
}
# Insert before the specified line only after checking the source digest.
# Equal consecutive probes bracket no code and measure their spacing.
WRAPPER_SITES = {
    12534: 2, 12588: 1, 5169: 1,
    5673: 1, 5688: 1, 5693: 1, 5700: 1, 5708: 1, 5713: 1, 5717: 1,
    5727: 1, 5743: 1, 5748: 1, 5760: 1, 5768: 1, 5773: 1, 5777: 1,
}
ENGINE_SITES = {
    4054: 1, 4073: 1, 4074: 1, 4078: 1, 4083: 1, 4138: 1, 4144: 1,
    14921: 1, 14922: 1, 14979: 1, 14980: 1,
    15354: 1, 15355: 1, 15383: 1, 15384: 1,
}


def read(path):
    txt = path.read_text(encoding="utf8")
    if path.name in DIGESTS and sha256(txt.encode()).hexdigest() != DIGESTS[path.name]:
        raise ValueError(f"unexpected source at {path}")
    return txt


def insert(txt, sites):
    lines = txt.splitlines(True)
    for index, repeat in sites.items():
        lines[index - 1] = "solana_program::log::sol_log_compute_units();\n" * repeat + lines[index - 1]
    return "".join(lines)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("artifacts", type=Path)
    parser.add_argument("wrapper", type=Path)
    parser.add_argument("engine", type=Path)
    args = parser.parse_args()
    dest = args.artifacts.resolve() / "attribution-rust"
    wrapper, engine = dest / "wrapper", dest / "engine"
    for directory in (wrapper, engine):
        (directory / "src").mkdir(exist_ok=False, parents=True)

    for name in ["lib.rs", "wide_math.rs", "v16.rs"]:
        txt = read(args.engine / "src" / name)
        if name == "v16.rs":
            txt = insert(txt, ENGINE_SITES)
        (engine / "src" / name).write_bytes(txt.encode())

    txt = read(args.wrapper / "src" / "v16_program.rs")
    (wrapper / "src" / "v16_program.rs").write_bytes(insert(txt, WRAPPER_SITES).encode())
    txt = read(args.engine / "Cargo.toml")
    txt = txt.replace("[dependencies]\n", '[dependencies]\nsolana-program = "=1.18.26"\n')
    (engine / "Cargo.toml").write_bytes(txt.encode())
    dependency = 'percolator = { git = "https://github.com/aeyakovenko/percolator", rev = "' + ENGINE + '" }'
    txt = read(args.wrapper / "Cargo.toml")
    if txt.count(dependency) != 2:
        raise ValueError("unexpected engine pin")
    (wrapper / "Cargo.toml").write_bytes(txt.replace(dependency, 'percolator = { path = "../engine" }').encode())
    txt = read(args.wrapper / "Cargo.lock")
    a = txt.index('name = "percolator"\n')
    b = txt.index("[[package]]", a)
    block = re.sub(r"^source = .+\n", "", txt[a:b], flags=re.M)
    block = block.replace(' "bytemuck",\n', ' "bytemuck",\n "solana-program 1.18.26",\n')
    (wrapper / "Cargo.lock").write_bytes((txt[:a] + block + txt[b:]).encode())
    output = dest / "sbf"
    output.mkdir()
    subprocess.run([
        "cargo", "build-sbf", "--no-rustup-override", "--skip-tools-install",
        "--manifest-path", str(wrapper / "Cargo.toml"), "--sbf-out-dir", str(output),
        "--", "--locked", "--offline",
    ], check=True, cwd=dest, env={**os.environ, "CARGO_TARGET_DIR": str(dest / "target")})
    data = (output / "percolator_prog.so").read_bytes()
    print("Rust diagnostic", len(data), sha256(data).hexdigest())


if __name__ == "__main__":
    main()
