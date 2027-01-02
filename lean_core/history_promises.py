"""Independent, read-only checks of selected Core history promises.

The layout and predicates below come from the pinned Lean Records.lean and
Core/Audit/{Accounts,Positions,Headline}.lean, not the Rootbit emitter.
All arithmetic uses mathematical nonnegative Python integers. Only disposable,
closed-world histories with all protocol records enumerated are in scope.
"""
from collections import defaultdict
from struct import unpack_from


def word(data, offset):
    return unpack_from("<Q", data, offset)[0]


def require(condition, property_name):
    if not condition:
        raise AssertionError(property_name)


def check_margins(header, legs):
    """SumsExact: compare the three header totals to the occupied places."""
    expected = tuple(sum(word(leg, offset) for leg in legs if leg[0])
                     for offset in (88, 72, 80))
    require(tuple(word(header, offset) for offset in (112, 120, 128)) == expected,
            "portfolio margin totals")
    for leg in legs:
        if not leg[0] or not leg[1]:
            require(not any(leg[72:96]), "empty/flat margin")


def check_coverage(vault_tokens, paid_money):
    # Every subset's obligations are <= the sum, since amounts are nonnegative.
    # Unpaid PnL and insFronted are accounting claims, not additional cash.
    require(all(value >= 0 for value in paid_money), "negative liability")
    total = sum(paid_money)
    require(total <= vault_tokens, "vault covers recorded money")
    return total


def check_snapshot(accounts, *, program, dex, vault, mint, token):
    """Check the selected promises against actual post-transaction bytes.

    All live program-owned accounts in the watched history must be recognized.
    This is a fixture invariant, not a chain-wide account discovery mechanism.
    It intentionally fails on an incomplete or unexpected record.
    """
    d = accounts[dex]
    require(d is not None and d.owner == program and d.lamports
            and len(d.data) == 80 and d.data[:4] == b"PDEX", "DEX record")
    require(d.data[8:72] == bytes(mint) + bytes(vault), "DEX vault/mint")
    v = accounts[vault]
    require(v is not None and v.owner == token and v.lamports
            and len(v.data) == 165, "classic vault account")
    data = v.data
    require(data[:64] == bytes(mint) + bytes(vault) and data[108] == 1
            and not any(data[72:76]) and not any(data[109:113])
            and not any(data[129:133]), "vault usability")

    markets = {}
    portfolios = {}
    for key, account in accounts.items():
        if key == dex or account is None or account.owner != program:
            continue
        require(account.lamports > 0, "live record lamports")
        data = account.data
        if len(data) == 472 and data[:4] == b"MKTP":
            require(data[16:48] == bytes(dex), "market DEX")
            markets[bytes(key)] = data
        elif len(data) == 904 and data[:4] == b"PFLO":
            require(data[8:40] == bytes(dex), "portfolio DEX")
            portfolios[bytes(key)] = data
        else:
            raise AssertionError("unrecognized protocol record in history")

    paid = []
    grouped = defaultdict(lambda: [0, 0, 0, 0])
    active_places = 0
    for data in portfolios.values():
        legs = [data[at:at + 96] for at in range(136, 904, 96)]
        check_margins(data, legs)
        paid.append(word(data, 104) + word(data, 112))
        seen = set()
        for leg in legs:
            if not leg[0]:
                require(not any(leg), "unused place is zero")
                continue
            active_places += 1
            market_id = word(leg, 8)
            market_key = bytes(leg[16:48])
            require(market_id not in seen, "unique market in portfolio")
            seen.add(market_id)
            require(market_key in markets, "position names a live market")
            market = markets[market_key]
            require(market_id == word(market, 8), "position market id")
            side, raw, pnl = leg[1], word(leg, 48), word(leg, 64)
            require(side in (0, 1, 2) and (side == 0) == (raw == 0)
                    and (side != 0 or pnl > 0), "position side and units")
            require(side == 0 or market[4] != 2, "resolved market positions")
            require(word(leg, 72) <= 2**57 and word(leg, 80) <= 2**57,
                    "recorded margin limits")
            sums = grouped[market_key]
            if side:
                sums[side - 1] += raw
                sums[3] += 1
            sums[2] += pnl

    for key, data in markets.items():
        require(word(data, 464) <= 10_000, "minimum buffer bounds")
        require(data[4] != 0 or word(data, 456) == 0, "active market has no wind-down timestamp")
        paid.append(sum(word(data, offset) for offset in (360, 368, 392, 400)))
        oi_long, oi_short, raw_long, raw_short = (
            word(data, offset) for offset in (320, 328, 336, 344))
        require(data[4] != 0 or oi_long == oi_short, "active market sides")
        require(oi_long <= raw_long <= 10**16 and oi_short <= raw_short <= 10**16
                and max(oi_long, oi_short) <= 10**13, "market unit limits")
        recorded = (raw_long, raw_short, word(data, 376), word(data, 352))
        require(all(part <= whole for part, whole in zip(grouped[key], recorded, strict=True)),
                "market covers recorded positions")
        pool, fronted = word(data, 360), word(data, 384)
        require(pool == 0 or fronted == 0, "pool and borrowed insurance")
        require(any(data[6:8]) or fronted == 0, "zero insurance lending cap")
        require(data[4] != 2 or fronted == 0, "resolved insurance lending")
        require(word(data, 408) <= word(data, 416), "resolved payout ratio")

    covered = check_coverage(word(v.data, 64), paid)
    return len(markets), len(portfolios), active_places, covered


def self_check():
    """Non-vacuity controls for the checker, not executable program inputs."""
    assert check_coverage(10, [2, 3, 5]) == 10
    assert check_coverage(11, [2, 3, 5]) == 10
    header = bytearray(136)
    check_margins(header, [bytes(96)] * 8)
    header[112:120] = (1).to_bytes(8, "little")
    for fn, label in ((lambda: check_coverage(9, [2, 3, 5]), "vault covers recorded money"),
                      (lambda: check_margins(header, [bytes(96)] * 8), "portfolio margin totals")):
        try:
            fn()
        except AssertionError as err:
            assert str(err) == label, err
        else:
            raise AssertionError("history promise checker did not reject its negative control")
