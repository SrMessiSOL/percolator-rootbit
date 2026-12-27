"""Retrieve the pinned Lean Core bytes using only public, finalized account data."""
import base64
from hashlib import sha256
import json
from pathlib import Path
import struct
import sys
from urllib.request import Request, urlopen
from solders.pubkey import Pubkey

CORE = Pubkey.from_string("5wKJyhyfQg7gWXkk6s8pMCCLBAFwzXJgsDNozaDDsGcp")
LOADER = Pubkey.from_string("BPFLoaderUpgradeab1e11111111111111111111111")
DIGEST = "02ac408ab31285572d2da7a64c628ac7b5432a99470f1c15376c1e3853fc26bf"
SIZE = 265912


def fetch():
    data_address = Pubkey.find_program_address([bytes(CORE)], LOADER)[0]
    payload = {"jsonrpc": "2.0", "id": 1, "method": "getMultipleAccounts",
               "params": [[str(CORE), str(data_address)], {"encoding": "base64", "commitment": "finalized"}]}
    req = Request("https://api.mainnet-beta.solana.com", json.dumps(payload).encode(),
                  {"Content-Type": "application/json"})
    with urlopen(req, timeout=30) as response:
        report = json.load(response)
    if "error" in report:
        raise RuntimeError(report["error"])
    program, data = report["result"]["value"]
    if not (program["executable"] and program["owner"] == data["owner"] == str(LOADER)
            and not data["executable"]):
        raise ValueError("unexpected loader")
    if base64.b64decode(program["data"][0], validate=True) != struct.pack("<I", 2) + bytes(data_address):
        raise ValueError("unexpected ProgramData reference")
    raw = base64.b64decode(data["data"][0], validate=True)
    if raw[:4] != struct.pack("<I", 3) or raw[12] != 0:
        raise ValueError("expected immutable ProgramData")
    elf = raw[45:45+SIZE]
    if len(elf) != SIZE or sha256(elf).hexdigest() != DIGEST or any(raw[45+SIZE:]):
        raise ValueError("Lean Core differs from 54c7ebe")
    print("Lean Core", len(elf), DIGEST, "slot", report["result"]["context"]["slot"])
    return elf


if __name__ == "__main__":
    blob = fetch()
    with Path(sys.argv[1]).open("xb") as f:
        f.write(blob)
