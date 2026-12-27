# Local deployment through the upgradeable loader

## Contract before implementation

Measure a fresh deployment for each V16 ELF in its own LiteSVM. Use signed
transactions through the built-in system program and upgradeable BPF loader
(v3), with only local ephemeral keys and simulated funds. Limit serialized
transactions to 1,232 bytes. Give ProgramData exactly the ELF payload length
plus its metadata. Require the full bytes at both stages, including the
expected loader metadata, authority, executable flags and account ownership.
The upload buffer must be retired after deployment.

Reconcile the payer balance with the two remaining rent-exempt deposits and
the sum of actual transaction fees. Show the temporary buffer deposit
separately. Exercise dispatch after the activation slot using an unknown V16
tag, and exclude that probe's fee from the deployment costs. A successful
direct load via `add_program` would not test these conditions.

This checks what the current compiler emits without changing the language
or depending on any particular compiler optimization. The same test applies
to both builds. It does not predict fees, rent parameters, scheduler
behavior or deployment success on a live network.

## Replay

From the port directory, use the pinned `solders==0.29.0` environment.
Pass the existing ELF paths as arguments. No compiler or RPC is involved.

```sh
python -IB tests/check_local_deploy.py percolator-cycle.so build/v16-sbf/percolator_prog.so
```

Each run signs one transaction to create and initialize a Buffer, then one
per 1,012-byte chunk (or smaller final chunk). The last transaction creates
the Program and invokes `DeployWithMaxDataLen`. The test reads back the
complete Buffer before deployment and the complete Program and ProgramData
afterward. It requires the Buffer to disappear. The two verification steps
after advancing one slot check invocation of the new program and its
`InvalidInstructionData` reply to tag 255. This dispatch probe only checks
activation. The economic suite checks valid histories separately.

## Current 31-tag build

The current ELF has SHA-256
`89dacb4608474fa60f6a656ea8496f8e653a71d72231e429f878f83d0191bbb4`.
The exact-capacity loader run for 1,695,576 bytes used 1,676 writes
and 1,678 transactions. The simulated balances were 1,141,440 lamports
on Program and 11,802,413,040 on ProgramData. Fees totaled 8,400,000
lamports. The payer debit was 11,811,954,480 lamports. CI repeats
this local deployment on the exact artifact before upload.

### Storage quote separate from simulated fees

The pinned VM uses different rent parameters from the cluster at the
time of measurement. Query [getMinimumBalanceForRentExemption](https://solana.com/docs/rpc/http/getminimumbalanceforrentexemption)
at finalized commitment for 36 and for the ELF size plus 45 bytes.
Add the two balances, with no unused capacity. The following read-only
mainnet-beta samples were bracketed by slots 486396369 and 486396482.
They are a snapshot. Re-query before considering any deployment.

| Image | ELF bytes | Retained lamports on Program and ProgramData |
|---|---:|---:|
| Rust V16 | 1,043,672 | 2,688,323,175 |
| Previous 30 tags | 1,714,456 | 4,415,591,975 |
| Same 30 tags with register allocation | 1,650,304 | 4,250,400,575 |
| Current 31 tags | 1,695,576 | 4,366,975,975 |

No transaction was submitted to mainnet. The retained balance depends
on allocated capacity. A smaller upgrade that keeps the old allocation
does not by itself release the difference. Fees depend on transaction
count, signing and fee policy. These quotes exclude them.

## Previous reference builds

These measurements identify two specific artifacts. Rerun the command for
new builds. All balances below are simulated lamports.

| Quantity | Rootbit variable-books | Rust V16 |
| --- | ---: | ---: |
| ELF bytes | 1,714,456 | 1,043,672 |
| Writes | 1,695 | 1,032 |
| Deployment transactions | 1,697 | 1,034 |
| Temporary Buffer balance | 11,933,762,160 | 7,265,105,520 |
| Program minimum balance | 1,141,440 | 1,141,440 |
| ProgramData minimum balance | 11,933,817,840 | 7,265,161,200 |
| Combined balance retained | 11,934,959,280 | 7,266,302,640 |
| Deployment fees spent | 8,495,000 | 5,180,000 |
| Net payer debit | 11,943,454,280 | 7,271,482,640 |

The debit includes the combined minimum balances and the measured fees
once. Adding the temporary Buffer balance again would double count it.
This capacity leaves no spare bytes for a larger upgrade. The calculation
excludes retries, priority fees and any capacity extension. The VM and
ephemeral keys are discarded at the end of the test.

The respective SHA-256 digests are
`9e2096f6d4fd937333e953cdb3bbed77c982c7dbc242242078554826889e15ac` and
`8c1d180ec7a0a37edb07069615e33e26659998452c0cbc0f4f4e9b22351bc961`.
As a separate local negative control, supplying just the first 64 bytes of
the Rootbit image reached the loader and failed during deployment with
`Failed to parse ELF file: invalid file header`.
