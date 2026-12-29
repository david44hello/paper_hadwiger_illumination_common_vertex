# What to Read — Lean 4 Formalization (Version 1, Partial)

This package is a partial formalization in Lean 4 (v4.37.1) of version 1 of *Polytopes Whose Pairwise Co-Illuminated Vertex Triples All Share Two Vertices Satisfy Hadwiger's (1957) Illumination Conjecture* (Dave Goel, Zenodo `doi:10.5281/zenodo.25744263`).

## Which Comments Count

Short comments in the library modules summarize the structure of the Lean development. What is proved is the Lean statement below the comment.

## Where the Formal Statements Live

1. **`HadwigerCommonVertex/Defs.lean`** — All package definitions referenced in the five compared statements: convex bodies, polytopes, parallelotopes, illumination, compatibility, antipodality, translate envelopes, strictness hypotheses, unblocked subgraphs, Gallai–Edmonds decomposition, component bounds, and the component criteria.
2. **`RegistryChallenge.lean`** — Statement-only challenge module declaring the 5 proved main results (`HadwigerCommonVertex.Registry.theorem_1_1`, `theorem_1_2`, `corollary_1_3`, `theorem_1_5`, `theorem_1_6`) for `comparator` verification against `RegistrySolution.lean`.
3. **`HadwigerCommonVertex/Paper/Statements.lean`** — Exact formal statements of those 5 main results proved directly from the implementation modules.
4. **`CLAIM_MAP.tsv`** — Mapping from every main result and supporting lemma in version 1 of the paper to its Lean declaration(s) or `not_formalized` status.

## Scope and Assumptions

- Five main results (`Theorem 1.1`, `Theorem 1.2`, `Corollary 1.3`, `Theorem 1.5`, `Theorem 1.6`), together with `Theorem 1.4(1)`, Lemmas 2.1–2.4, Tutte–Berge / Gallai–Edmonds, Lemma 4.1, Proposition 4.2, Lemma 5.2, and Lemma 5.3(1), are proved from Lean's three standard axioms with no custom axioms, no `sorry`, no `native_decide`, and no external computation.
- No step of the paper's proofs is assumed as a hypothesis in any proved theorem.
- Theorem 5.1 (`thm:sides`) and the full Theorem 1.4(2) dispatch over side partitions (`thm:decomp` part 2) are not formalized in this partial release.
- The reusable no-triple foundation (`HadwigerNoTriple/*`, from Goel `doi:10.5281/zenodo.25725662`, Lean `v4.37.1`) is included and compiled from source inside the package, providing machine-checked proofs of Danzer–Grünbaum's antipodal parallelotope characterization and the no-triple illumination bound.
- The general Hadwiger illumination conjecture remains open.
