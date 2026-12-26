# Percolator on Rootbit

Experimental migration of selected Percolator v16 instructions to [Rootbit](https://github.com/SrMessiSOL/rootbit/tree/develop) for Solana. This repository is an independent engineering exercise. Its binaries are incomplete, unaudited and intended only for local differential testing. Do not deploy or use with funds.

The reference is the Rust wrapper at da64be639168b496833dd4c701607a94fcb06b6c and the engine at 143e68c4917e. Each execution compares transaction outcomes, account bytes, inner instructions and fees on separate local virtual machines. Compute cost is reported separately. A rejected transaction and a successful one always count as different outcomes under the same budget.
