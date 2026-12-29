-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerCommonVertex.Defs
public import HadwigerCommonVertex.Integrated
public import HadwigerCommonVertex.VertexCover
public import HadwigerCommonVertex.SparseBarrier
public import HadwigerCommonVertex.DecompPart2

/-!
# Paper Main Statements — Version 1 (Partial Formalization)

Exact formal statements of the 5 main results of version 1 of
*Polytopes Whose Pairwise Co-Illuminated Vertex Triples All Share Two Vertices Satisfy
Hadwiger's (1957) Illumination Conjecture* proved in this partial release:

1. `theorem_1_1` (`\label{thm:polytopes}`, Theorem 1.1)
2. `theorem_1_2` (`\label{thm:integrated}`, Theorem 1.2)
3. `corollary_1_3` (`\label{cor:trifree}`, Corollary 1.3)
4. `theorem_1_5` (`\label{thm:vcover}`, Theorem 1.5)
5. `theorem_1_6` (`\label{thm:sparse}`, Theorem 1.6)

Note: Theorem 1.4(1) (`DecompPart1.theorem_1_4_part1_proof`), Lemma 5.2 (`SidesGeom`),
and Lemma 5.3(1) (`SidesRuns`) are also proved in the library. Theorem 5.1 (`\label{thm:sides}`)
and the full Theorem 1.4(2) dispatch over side partitions (`\label{thm:decomp}`) are not yet
formalized in this partial release.
-/

open MeasureTheory Set Finset
open scoped Pointwise ENNReal Classical

@[expose] public section

namespace HadwigerCommonVertex.Paper

/-- **Theorem 1.1 (`\label{thm:polytopes}`):**
Let `P ⊆ ℝ^d` (`d ≥ 1`) be a `d`-dimensional polytope (`IsConvexBody P ∧ IsPolytope P`),
and let `q ∈ ext(P)` be one of its vertices.
1. If no direction illuminates three vertices of `P` other than `q`, then `I(P) ≤ 2^d`.
2. If `P` has another vertex `y ∈ ext(P) \ {q}` such that any three pairwise compatible
   vertices of `P` include both `q` and `y`, then `I(P) ≤ 2^d`, with equality precisely when
   `P` is a parallelotope. -/
theorem theorem_1_1 {d : ℕ} (hd : 1 ≤ d) {P : Set (Fin d → ℝ)}
    (hP : IsConvexBody P) (hPoly : IsPolytope P)
    {q : Fin d → ℝ} (hq : q ∈ P.extremePoints ℝ) :
    (NoLitTriple P (P.extremePoints ℝ \ {q}) → illuminationNumber P ≤ 2 ^ d) ∧
    (∀ y ∈ P.extremePoints ℝ, y ≠ q →
      (∀ a ∈ P.extremePoints ℝ, ∀ b ∈ P.extremePoints ℝ, ∀ c ∈ P.extremePoints ℝ,
        AreCompatible P a b → AreCompatible P b c → AreCompatible P a c →
          (q = a ∨ q = b ∨ q = c) ∧ (y = a ∨ y = b ∨ y = c)) →
      illuminationNumber P ≤ 2 ^ d ∧
        (illuminationNumber P = 2 ^ d ↔ IsParallelotope P)) :=
  DecompPart2.theorem_1_1_proof hd hP hPoly hq

/-- **Theorem 1.2 (`\label{thm:integrated}`):**
Let `K ⊆ ℝ^d` (`d ≥ 1`) be a compact convex body with interior `U = interior K`, let
`Q, C ⊆ ∂K` be finite disjoint sets with `G = compatGraph K C` triangle-free, let `A ⊆ C`,
and let `μ` be a Borel probability measure concentrated on `U` (`μ U = 1`). Then:
- `V_μ(Q ∪ A) - V_μ(Q) ≥ ∫ t in U, (|W_A(t)| + o(t) - r(t)) / 2 dμ(t)` (with integrable integrand);
- (1) `r(t) = 0` identically on `U` whenever `|Q| ≤ 1`;
- (2) `r(t) ≤ ⌊4 |Q| / 5⌋` for all `t ∈ U`, and `r(t) = 0` for all `t ∈ U` whenever every odd
  cycle of `H[A]` has length at least `2(|Q| + β) + 1`. -/
theorem theorem_1_2 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Q C A : Finset (Fin d → ℝ)}
    (hQ : (Q : Set (Fin d → ℝ)) ⊆ frontier K)
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hDisj : Disjoint Q C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hAC : A ⊆ C)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1) :
    let ψ : (Fin d → ℝ) → ℝ := fun t =>
      ((activeSet K Q A t).card +
        (oddComponentsCount (unblockedGraph K Q (activeSet K Q A t)) : ℝ) -
        (slotPenalty K Q A t : ℝ)) / 2
    IntegrableOn ψ (interior K) μ ∧
    (∫ t in interior K, ψ t ∂μ) ≤
      translateEnvelope μ ((Q ∪ A : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) -
        translateEnvelope μ (Q : Set (Fin d → ℝ)) ∧
    (Q.card ≤ 1 → ∀ t ∈ interior K, slotPenalty K Q A t = 0) ∧
    (∀ t ∈ interior K, slotPenalty K Q A t ≤ (4 * Q.card) / 5) ∧
    ((∀ (k : ℕ) (f : Fin k → A), IsOddCycleMap (unblockedGraph K Q A) k f →
        2 * (Q.card + betaCount K Q A) + 1 ≤ k) →
      ∀ t ∈ interior K, slotPenalty K Q A t = 0) :=
  Integrated.theorem_1_2_proof hd hK hQ hC hDisj hTF hAC μ hμ

/-- **Corollary 1.3 (`\label{cor:trifree}`):**
If `K ⊆ ℝ^d` (`d ≥ 1`) is a convex body and `C ⊆ ∂K` is finite with triangle-free compatibility
graph `G`, then `m(C) ≤ V_μ(C)` for every Borel probability measure `μ` concentrated on
`interior K`. Under the strictness hypotheses for `(C, μ)`, the inequality is strict. -/
theorem corollary_1_3 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C : Finset (Fin d → ℝ)}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hTF : IsTriangleFree (compatGraph K C))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1) :
    (minLights K (C : Set (Fin d → ℝ)) : ℝ) ≤ translateEnvelope μ (C : Set (Fin d → ℝ)) ∧
    (StrictnessHypotheses K C μ →
      (minLights K (C : Set (Fin d → ℝ)) : ℝ) < translateEnvelope μ (C : Set (Fin d → ℝ))) :=
  Integrated.corollary_1_3_proof hd hK hC hTF μ hμ

/-- **Theorem 1.5 (`\label{thm:vcover}`):**
In case (2) of Theorem 1.4, if `J` satisfies the allowed-edge vertex cover criterion
(`SatisfiesVcoverCriterion K q J`), then `J` satisfies both the weak and strict component
bounds (`StrictComponentBound K C q J`). In particular, this holds whenever all supported pairs
in `J` share a common endpoint (or there are none). -/
theorem theorem_1_5 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hCase2 : IsCase2Component K C q J) :
    (SatisfiesVcoverCriterion K q J → StrictComponentBound K C q J) ∧
    ((∃ y ∈ J, ∀ u ∈ J, ∀ v ∈ J, IsSupportedPair K q u v → u = y ∨ v = y) →
      SatisfiesVcoverCriterion K q J ∧ StrictComponentBound K C q J) :=
  VertexCover.theorem_1_5_proof hd hK hCase2

/-- **Theorem 1.6 (`\label{thm:sparse}`):**
In case (2) of Theorem 1.4, if `B, X ⊆ J` are disjoint subsets satisfying the sparse variable
barrier hypotheses (`IsSparseBarrier K q J useLJ B X`) with `J_0 = L_J` (`useLJ = true`) or
`J_0 = H[J]` (`useLJ = false`), then `J` satisfies the weak component bound. If moreover
`useLJ = true` or `B ∪ X ≠ ∅`, then `J` also satisfies the strict component bound. -/
theorem theorem_1_6 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hCase2 : IsCase2Component K C q J)
    {useLJ : Bool} {B X : Finset J}
    (hSparse : IsSparseBarrier K q J useLJ B X) :
    WeakComponentBound K C q J ∧
    ((useLJ = true ∨ (B ∪ X).Nonempty) → StrictComponentBound K C q J) :=
  SparseBarrier.theorem_1_6_proof hd hK hCase2 hSparse

end HadwigerCommonVertex.Paper
