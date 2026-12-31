"""Read the withdrawal and the three close operations from the linked project.

The positions loop has its own interpreter in source_lookup.py. The Lean
projection keeps the external settlement and price conditions explicit.
"""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from current_core import CURRENT_COMPILER, UPSTREAM, verify_image
from port_cli import WIDTH, require

PREFIX = re.compile(r"""program withdraw_collateral
checked integers
input (?P<args>tag:u8 amount:u64)
account dex owned magic:u32 vault_bump:u8 decimals:u8 options:opaque2 quote:pubkey vault_address:pubkey serial:u64
account portfolio mut owned (?P<fields>magic:u32 bankrupt:u32 exchange:pubkey trader:pubkey matcher:pubkey capital:u64 locked:u64 maintenance:u64 initial:u64 positions:opaque768)
account owner signer
account destination mut
account mint
account vault mut
callee spl "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"
account markets remaining lookup 248
require tag == (?P<opcode>7) else 30
require dex\.lamports != 0 else 31
require dex\.magic == 1480934480 else 100
require portfolio\.lamports != 0 else 31
require portfolio\.magic == 1330398800 else 100
require portfolio\.exchange == dex\.key else 127
require portfolio\.trader == owner\.key else 111
require dex\.quote == mint\.key else 112
require dex\.vault_address == vault\.key else 113
require destination\.lamports != 0 else 31
require vault\.lamports != 0 else 31
require amount > (?P<minimum>0) else 103
let now:u64 = clock_slot\(\)
""")

DEBIT = re.compile(r"""var resolved:u64 = amount
if amount == (?P<sentinel>[0-9]+)
    resolved = portfolio\.capital
end
require resolved <= portfolio\.capital else 108
let left:u64 = portfolio\.capital - resolved
require portfolio\.locked <= (?P<limit>[0-9]+) - left else 34
require left \+ portfolio\.locked >= portfolio\.initial else 107
portfolio\.capital = left
portfolio\.bankrupt = (?P<reset>0)
invoke\(spl,\[write\(vault\),read\(mint\),write\(destination\),sign_with\(vault, \["dvlt", dex\.key, explicit_bump\(dex\.vault_bump\)\]\)\],\[u8\(12\),u64\(resolved\),u8\(dex\.decimals\)\]\)
log64\(tag, resolved, 0, 0, 0\)
accept
""")


def reify(raw):
    before, rest = raw.decode("ascii").split("for i in 0..8\n")
    scan, after = rest.split("\ndone\n")
    prefix, debit = PREFIX.fullmatch(before), DEBIT.fullmatch(after)
    require(prefix, "unsupported withdrawal prefix: " + before)
    require(debit, "unsupported withdrawal debit: " + after)
    require(scan and all(re.match(r"    +(?:if |let |var |lookup |reg\d+ = |require |else$|end(?:lookup)?$)", line)
                         for line in scan.splitlines()), "unexpected position scan effect: " + scan)
    operands = prefix.groupdict() | debit.groupdict()
    for key in ("sentinel", "limit"):
        require(operands[key] == str(2**64 - 1), "unexpected withdrawal " + key)
    for group, size in (("args", "ixSize"), ("fields", "size")):
        offset = 0
        for field in operands.pop(group).split():
            name, kind = field.split(":")
            operands[name] = str(offset)
            offset += int(kind[6:]) if kind.startswith("opaque") else WIDTH[kind]
        operands[size] = str(offset)
    operands["sha256"] = sha256(raw).hexdigest()
    template = (HERE/"CoreWithdraw.lean.in").read_text(encoding="utf8")
    return re.sub(r"@(\w+)@", lambda m: operands[m[1]], template)


FORM = re.compile(r"""program retire_portfolio
checked integers
input tag:u8
account portfolio mut owned (?P<header>magic:u32 bankrupt:u32 exchange:pubkey trader:pubkey matcher:pubkey capital:u64 locked:u64 maintenance:u64 initial:u64 positions:opaque768)
account beneficiary signer mut
require portfolio\.lamports != 0 else 31
require portfolio\.magic == (?P<marker>\d+) else 100
require portfolio\.trader == beneficiary\.key else 111
require portfolio\.capital == 0 else 119
require portfolio\.locked == 0 else 119
require portfolio\.maintenance == 0 else 119
require portfolio\.initial == 0 else 119
for i in 0\.\.(?P<count>\d+)
    require load8\(portfolio, (?P<base>\d+) \+ i \* (?P<stride>\d+)\) == 0 else 119
done
require beneficiary\.lamports <= (?P<max>\d+) - portfolio\.lamports else 34
let now:u64 = clock_slot\(\)
close\(portfolio, beneficiary, portfolio\.trader\)
log64\(tag, now, 0, 0, 0\)
accept
""")


BOUNTY = re.compile(r"""program close_emptied
checked integers
input tag:u8
account portfolio mut owned (?P<header>magic:u32 bankrupt:u8 flag1:u8 flag2:u8 flag3:u8 exchange:pubkey trader:pubkey matcher:pubkey capital:u64 locked:u64 maintenance:u64 initial:u64 positions:opaque768)
account beneficiary mut
require portfolio\.lamports != 0 else 31
require portfolio\.magic == (?P<marker>\d+) else 100
require portfolio\.bankrupt == 1 else 119
require portfolio\.flag1 == 0 else 119
require portfolio\.flag2 == 0 else 119
require portfolio\.flag3 == 0 else 119
require portfolio\.capital == 0 else 119
require portfolio\.locked == 0 else 119
require portfolio\.maintenance == 0 else 119
require portfolio\.initial == 0 else 119
for i in 0\.\.(?P<count>\d+)
    require load8\(portfolio, (?P<base>\d+) \+ i \* (?P<stride>\d+)\) == 0 else 119
done
require beneficiary\.lamports <= (?P<max>\d+) - portfolio\.lamports else 34
let now:u64 = clock_slot\(\)
close\(portfolio, beneficiary, public_bounty\(portfolio\.bankrupt\)\)
log64\(tag, now, 0, 0, 0\)
accept
""")

MARKET = re.compile(r"""program retire_market
checked integers
input tag:u8
account market mut owned (?P<header>magic:u32 status:u8 header:opaque171 rent_to:pubkey settings:opaque144 active_legs:u64 pool:u64 insurance:u64 positive_pnl:u64 fronted:u64 buffer:u64 accrued:u64 reserved:opaque48 wind_down_terms:opaque16)
account destination mut
require market\.lamports != 0 else 31
require market\.magic == (?P<marker>1347701581) else 100
require market\.status == (?P<resolved>2) else 101
require market\.rent_to == destination\.key else 111
require market\.active_legs == 0 else 119
require market\.positive_pnl == 0 else 119
require market\.pool == 0 else 119
require market\.insurance == 0 else 119
require market\.buffer == 0 else 119
require market\.accrued == 0 else 119
require destination\.lamports <= (?P<max>18446744073709551615) - market\.lamports else 34
let now:u64 = clock_slot\(\)
close\(market, destination, public_refund\(market\.rent_to\)\)
log64\(tag, now, 0, 0, 0\)
accept
""")

CLOSES = {
    "19": (FORM, "close_portfolio.root", "IxOp.closeAccount", "ClosePortfolio.closePortfolioEntry", "CoreClose"),
    "26": (MARKET, "close_market.root", "IxOp.closeMarket", "CloseMarket.closeMarketEntry", "CoreMarketClose"),
    "27": (BOUNTY, "close_emptied.root", "IxOp.closeEmptied", "ClosePortfolio.closeEmptiedEntry", "CoreEmptied"),
}


def close(project, meta, inventory, tag):
    pattern, filename, operation, entry, module = CLOSES[tag]
    row = inventory["selectors"][tag]
    raw = (project/filename).read_bytes()
    require(row["linked_only"] and row["generated"] and row["operation"] == operation
            and row["output"] == filename and row["entry"] == entry
            and row["source_sha256"] == meta["bindings"][tag]["source"] == sha256(raw).hexdigest(),
            "unexpected close binding " + str(row))
    form = pattern.fullmatch(raw.decode("ascii"))
    require(form, "new close shape needs review: " + raw.decode())
    values = form.groupdict()
    offset = 0
    for field in values.pop("header").split():
        name, kind = field.split(":")
        values[name] = str(offset)
        offset += int(kind[6:]) if kind.startswith("opaque") else WIDTH[kind]
    if tag == "27":
        require([values[k] for k in ("bankrupt", "flag1", "flag2", "flag3")] == ["4", "5", "6", "7"],
                "bankruptcy flag must use all four little-endian bytes")
    if tag != "26":
        require(values["positions"] == values["base"] and offset == int(values["base"]) +
                int(values["stride"])*int(values["count"]), "incomplete portfolio scan")
        require(values["marker"] == "1330398800" and values["max"] == str(2**64 - 1), "close constants")
    values.update(size=str(offset), digest=row["source_sha256"])
    template = (HERE/(module+".lean.in")).read_text(encoding="utf8")
    print("Bound close", tag, "to the emitted source", row["source_sha256"])
    return re.sub(r"@(\w+)@", lambda m: values[m[1]], template)


def main(project):
    meta = json.loads((project/"build.json").read_bytes())
    inventory = json.loads((project/"inventory.json").read_bytes())
    upstream = json.loads((project/"upstream.json").read_bytes())
    verify_image(meta, (project/"program.elf").read_bytes())
    require(upstream["reference"] == meta["reference"] == UPSTREAM
            and meta["compiler"] == CURRENT_COMPILER
            and inventory["complete"] and not inventory["missing"]
            and meta["complete"] and not meta["manual"] and 7 in meta["generated"],
            "expected the reviewed current project")
    row = inventory["selectors"]["7"]
    raw = (project/"lookup.root").read_bytes()
    handler = "Percolator/Core/Impl/WithdrawCollateral.lean"
    require(row["generated"] and not row["linked_only"] and row["output"] == "lookup.root"
            and row["operation"] == "IxOp.withdrawCollateral"
            and row["entry"] == "Withdraw.withdrawEntry"
            and row["handler_sha256"] == upstream["files"][handler]["normalized"]
            and sha256(raw).hexdigest() == row["source_sha256"] == meta["bindings"]["7"]["source"],
            "selector 7 source binding " + str(row))
    template = (HERE/"CoreExit.lean.in").read_text(encoding="utf8")
    closes = "\n".join(close(project, meta, inventory, tag) for tag in CLOSES)
    result = template.replace("@withdraw@", reify(raw)).replace("@close@", closes)
    (project/"CoreExit.lean").write_text(result, encoding="utf8")
    print("Reified selector 7 amount, guards and portfolio update", row["source_sha256"])


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
