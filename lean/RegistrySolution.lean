-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerCommonVertex.Paper.Statements

/-!
# RegistrySolution — Version 1 (Partial Formalization)

Solution file matching `RegistryChallenge` theorem-for-theorem.
-/

open MeasureTheory Set Finset HadwigerCommonVertex
open scoped Pointwise ENNReal Classical

@[expose] public section

namespace HadwigerCommonVertex.Registry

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
  HadwigerCommonVertex.Paper.theorem_1_1 hd hP hPoly hq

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
  HadwigerCommonVertex.Paper.theorem_1_2 hd hK hQ hC hDisj hTF hAC μ hμ

theorem corollary_1_3 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C : Finset (Fin d → ℝ)}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hTF : IsTriangleFree (compatGraph K C))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1) :
    (minLights K (C : Set (Fin d → ℝ)) : ℝ) ≤ translateEnvelope μ (C : Set (Fin d → ℝ)) ∧
    (StrictnessHypotheses K C μ →
      (minLights K (C : Set (Fin d → ℝ)) : ℝ) < translateEnvelope μ (C : Set (Fin d → ℝ))) :=
  HadwigerCommonVertex.Paper.corollary_1_3 hd hK hC hTF μ hμ

theorem theorem_1_5 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hCase2 : IsCase2Component K C q J) :
    (SatisfiesVcoverCriterion K q J → StrictComponentBound K C q J) ∧
    ((∃ y ∈ J, ∀ u ∈ J, ∀ v ∈ J, IsSupportedPair K q u v → u = y ∨ v = y) →
      SatisfiesVcoverCriterion K q J ∧ StrictComponentBound K C q J) :=
  HadwigerCommonVertex.Paper.theorem_1_5 hd hK hCase2

theorem theorem_1_6 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hCase2 : IsCase2Component K C q J)
    {useLJ : Bool} {B X : Finset J}
    (hSparse : IsSparseBarrier K q J useLJ B X) :
    WeakComponentBound K C q J ∧
    ((useLJ = true ∨ (B ∪ X).Nonempty) → StrictComponentBound K C q J) :=
  HadwigerCommonVertex.Paper.theorem_1_6 hd hK hCase2 hSparse

end HadwigerCommonVertex.Registry
