# Polytopes Whose Pairwise Co-Illuminated Vertex Triples All Share Two Vertices Satisfy Hadwiger's (1957) Illumination Conjecture

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/XNXNN.NTSVG  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25744263  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25744262

## Abstract

Hadwiger's illumination conjecture says that the boundary of every convex body in ℝ^d can be illuminated by at most 2^d directions, and that only parallelotopes need all 2^d. Call two vertices of a polytope compatible, or co-illuminated, if one direction illuminates both. We prove the conjecture for every polytope that has two vertices q and y such that any three pairwise compatible vertices include both q and y. For the bound 2^d alone it is enough that no direction illuminates three vertices other than q. More generally, let C be a finite set of boundary points of a convex body K, no three of them pairwise compatible, and let Z consist of C and one more boundary point. We compare the minimum number m(Z) of directions that illuminate Z with the volume of K + Z divided by the volume of K, and with the least mass V_μ(Z) of a measure that majorizes all translates, by points of Z, of a probability measure μ on the interior of K. We reduce the inequality m(Z) ≤ V_μ(Z), and its strict form, to the connected components of a graph on a part of C, and we prove the inequality under each of three conditions that can be checked on every component separately. The main tool is a lower bound, for any finite number of additional points, in terms of the odd components of the graph that remains on the points of C not illuminated from the additional ones. Without such conditions the inequality remains open, and so does the general conjecture.

## Contents

- `paper/hadwiger_illumination_common_vertex_v1.pdf`: the paper (v1, 35 pages).
- `paper/hadwiger_illumination_common_vertex_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 (`v4.37.1`) partial formalization (`RegistryChallenge.lean`, `RegistrySolution.lean`, `CLAIM_MAP.tsv`, `WHAT_TO_READ.md`, `scripts/check.sh`).
- `LICENSE`: copyright and licensing terms.
- `SHA256SUMS`: checksums of the files.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_hadwiger_illumination_common_vertex/tree/main/lean

The `lean/` folder contains a partial Lean 4 (`v4.37.1`) formalization of version 1 of the paper, checked with Lean 4, `nanoda`, and `lake comparator` (`RegistryChallenge.lean`, `RegistrySolution.lean`, `CLAIM_MAP.tsv`, `WHAT_TO_READ.md`, and `scripts/check.sh`). Five of the seven main results (Theorem 1.1, Theorem 1.2, Corollary 1.3, Theorem 1.5, and Theorem 1.6, together with Theorem 1.4(1)) are proved unconditionally using only Lean's three standard axioms, with no custom axioms, no `sorry`, and no external results or computer checks assumed. Theorem 5.1 and full Theorem 1.4(2) are not formalized in this partial release (summarized in [`lean/README.md`](https://github.com/david44hello/paper_hadwiger_illumination_common_vertex/blob/main/lean/README.md) and [`lean/WHAT_TO_READ.md`](https://github.com/david44hello/paper_hadwiger_illumination_common_vertex/blob/main/lean/WHAT_TO_READ.md)).

## License

- The paper (`paper/`) and Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](https://github.com/david44hello/paper_hadwiger_illumination_common_vertex/blob/main/LICENSE) and [`lean/NOTICE`](https://github.com/david44hello/paper_hadwiger_illumination_common_vertex/blob/main/lean/NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_common_vertex/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_common_vertex/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 07:55:43 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982131** (`2026-12-29 08:04:52 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_common_vertex/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_common_vertex/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (37 files: `lean/`) | RFC 3161 (DigiCert): `2026-12-29 22:52:28 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 22:52 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
