# Checking the second pass against upstream Rust

## Question and expected behavior

Does the selective post-write strategy produce a state that fails the original engine's own second pass? After any successful nonzero transfer, take the actual market and portfolio bytes returned by the integrated ELF. Require the upstream portfolio and market checks to succeed on those bytes. Require a failed operation to restore the previous state. Never change a production validation to measure its cost.

Reusing only a duplicated Rootbit check would leave shared omissions untested. [The host validator](../tests/validate_post.rs) calls the Rust wrapper's market and portfolio readers and the engine's `validate_with_market` and `validate_shape` directly. It checks that those calls preserve the input bytes. This is independent of the Rootbit implementation of each predicate. The host check runs outside LiteSVM and contributes zero CU to the measurements.

## Procedure

[The replay](../tests/check_histories.py) starts at 50 snapshots obtained by invoking the upstream program locally. Capacities are 1, 2 and 5. Trade fees are 0 and 30 bps. Snapshots cover funding, insurance, opening and closing positions, and resolution. A deterministic Python 3.13 generator with seed 20261226 picks 24 sequential transfer attempts per snapshot, including zero, small amounts, balances, capital limits and integer boundaries. Both programs receive the same signed bytes. The rollback path leaves the next step at the previous state.

Each step compares reference sBPF, integrated sBPF and a separate single-operation diagnostic with an extra pass over identity, views and receipts. Compare all four state accounts, transaction errors, inner instructions, message bytes and fees. Independently reconstruct account bytes on success. Advance only after agreement. Each step starts a fresh VM with the last agreed four accounts. The fee payer and slot are reset, so these are state transition chains, not a replay of block scheduling or payer depletion.

## Results

| Check | Deposit | Withdraw | Total |
|---|---:|---:|---:|
| Successful transitions | 272 | 131 | 403 |
| Nonzero commits revalidated by the original Rust predicates | 229 | 99 | 328 |

All 1,200 transitions agreed, including 797 rollbacks. The other 75 successes transferred zero, so they are outside the nonzero post-write check. Keep these results separate from the 5,450-row integration workload and the 678 duplicate-pass controls. Counts are neither independent trials nor a proof over arbitrary histories.

## Reproduce

Start with [the pinned wrapper checkout, dependencies and release ELF](INTEGRATION.md#prepare-the-reference-and-local-vm). Return to the host Rust toolchain, with a matching Cargo and rustc. This run used host rustc 1.95.0 with the wrapper default features. Use a fresh output path. On Windows append .exe to the output and validator executable names.

~~~sh
cargo build --locked --offline --lib --manifest-path ../percolator-prog/Cargo.toml --target-dir build/host
rustc --edition 2021 tests/validate_post.rs --extern percolator_prog=build/host/debug/libpercolator_prog.rlib -L dependency=build/host/debug/deps -o build/validate_post
python -I tests/check_histories.py build --validator build/validate_post
~~~

Without the validator argument only the VM and independent byte comparisons run. The driver explicitly reports the skip. A host success covers these postconditions on these outputs. It cannot establish rejection priority, all account permissions, all preceding wrapper checks, arbitrary configured assets, native token wrapping or delegated SPL authority. Review [the validation map](CONTRACT.md) and [the measured budget exceptions](ATTRIBUTION.md).
