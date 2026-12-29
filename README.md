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
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 07:55:43 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982131** (`2026-12-29 08:04:52 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
