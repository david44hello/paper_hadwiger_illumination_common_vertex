<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Partial formalization: 5 of the 7 main results of version 1 of the paper (Theorem 1.1, Theorem 1.2, Corollary 1.3, Theorem 1.5, and Theorem 1.6) are proved using only Lean's three standard axioms, with no external results assumed; Theorem 5.1 and full Theorem 1.4(2) are not formalized in this partial release. Comparator checks that the 5 proved theorems match their stated Lean declarations in `RegistryChallenge.lean`; it does not check them against the paper's prose.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the 5 proved theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed (5 of 5) |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hadwiger_illumination_common_vertex/
<!-- LIVE-LINKS-END -->

# Hadwiger Illumination When Compatible Triples Share Two Vertices (Lean 4 Formalization — Partial)

Theorem numbers as in version 1 of the paper.

Lean 4 source: https://github.com/david44hello/paper_hadwiger_illumination_common_vertex/tree/main/lean
Repository front page: https://github.com/david44hello/paper_hadwiger_illumination_common_vertex

Partial formalization in Lean 4 (v4.37.1) of version 1 of
*Polytopes Whose Pairwise Co-Illuminated Vertex Triples All Share Two Vertices Satisfy Hadwiger's (1957) Illumination Conjecture*
(Dave Goel, Zenodo `doi:10.5281/zenodo.25744263`). All 5 checked statements (Theorem 1.1, Theorem 1.2, Corollary 1.3, Theorem 1.5, and Theorem 1.6) are proved unconditionally using only Lean's three standard axioms, with no custom axioms, no `sorry`, and no external computation (checked with `lake comparator` and `nanoda`).

## Proved Main Theorems (`RegistryChallenge.lean` / `HadwigerCommonVertex/Paper/Statements.lean`)

This partial release proves **5 of the 7 main results** from Lean's three standard axioms, with no `sorry`, no custom axioms, and no external computation:

- `HadwigerCommonVertex.Registry.theorem_1_1` — Theorem 1.1 (`thm:polytopes`): For a `d`-dimensional polytope `P` (`d ≥ 1`) with vertex `q`: (1) if no direction illuminates three vertices of `P` other than `q`, then `I(P) ≤ 2^d`; (2) if `P` has another vertex `y ≠ q` such that any three pairwise compatible vertices of `P` include both `q` and `y`, then `I(P) ≤ 2^d`, with equality if and only if `P` is a parallelotope.
- `HadwigerCommonVertex.Registry.theorem_1_2` — Theorem 1.2 (`thm:integrated`): For a compact convex body `K ⊆ ℝ^d` (`d ≥ 1`), finite disjoint `Q, C ⊆ ∂K` with `compatGraph K C` triangle-free, `A ⊆ C`, and Borel probability measure `μ` concentrated on `interior K`, proves `IntegrableOn ψ (interior K) μ`, `∫ t in interior K, ψ t ∂μ ≤ V_μ(Q ∪ A) - V_μ(Q)`, and the slot-penalty bounds (`r(t) = 0` for `|Q| ≤ 1`, `r(t) ≤ ⌊4|Q|/5⌋`, and `r(t) = 0` when every odd cycle of `H[A]` has length at least `2(|Q| + β) + 1`).
- `HadwigerCommonVertex.Registry.corollary_1_3` — Corollary 1.3 (`cor:trifree`): `m(C) ≤ V_μ(C)` when the compatibility graph of `C` is triangle-free. The inequality is strict if also `C` is in convex position, contains a compatible pair, and `μ` has full interior support.
- `HadwigerCommonVertex.Registry.theorem_1_5` — Theorem 1.5 (`thm:vcover`): For a component `J` in case (2) of Theorem 1.4, an allowed-edge vertex cover of the supported pairs of `q` in `J` implies both the weak and strict component bounds (in particular whenever all supported pairs in `J` share a common endpoint, or there are none).
- `HadwigerCommonVertex.Registry.theorem_1_6` — Theorem 1.6 (`thm:sparse`): For a component `J` in case (2) of Theorem 1.4, sparse variable barriers give the weak component bound. They give the strict component bound if `J₀ = L_J` (`useLJ = true`) or `B ∪ X ≠ ∅`.

The library also proves Theorem 1.4(1) (`DecompPart1.theorem_1_4_part1_proof`), Lemmas 2.1–2.4, the self-contained Tutte–Berge and Gallai–Edmonds theorems, Lemma 4.1, Proposition 4.2, Lemma 5.2 (`SidesGeom`), and Lemma 5.3(1) (`SidesRuns`).

## Not Formalized in This Partial Release

- Theorem 5.1 (`thm:sides`, Section 5.3–5.4: side-partition weak and strict component bounds and dominated-leaf persistence) and the full Theorem 1.4(2) dispatch over side partitions (`thm:decomp` part 2) are not included in this partial release.
- The general Hadwiger illumination conjecture remains open.

All package definitions used in the five compared statements live in `HadwigerCommonVertex/Defs.lean`. Statements are in `RegistryChallenge.lean` and `HadwigerCommonVertex/Paper/Statements.lean`. See [WHAT_TO_READ.md](WHAT_TO_READ.md) for a guide to the files.

## How to verify

From the `lean/` directory:

```bash
bash scripts/check.sh
lake --no-cache comparator --config=comparator.json
```

## License

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).
