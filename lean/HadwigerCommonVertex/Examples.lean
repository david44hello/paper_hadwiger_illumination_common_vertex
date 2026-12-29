-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerCommonVertex.Basic

/-!
# Concrete Non-Vacuous Witnesses for `HadwigerCommonVertex.Defs`

Verifies that core definitions (`IsConvexBody`, `IsPolytope`, `IsParallelotope`,
`NoLitTriple`, `AreCompatible`, `IsTriangleFree`, `HasPerfectMatching`) are realized by
concrete, non-degenerate polytopes and boundary families in `ℝ^2` (specifically the unit square
`[0, 1]^2` with vertices and compatible boundary midpoints).
-/

open MeasureTheory Set Finset
open scoped Pointwise ENNReal Classical

@[expose] public section

namespace HadwigerCommonVertex.Examples

/-- The unit square `[0, 1]^2` is a `2`-dimensional parallelotope and convex polytope with
illumination number `4 = 2^2`. -/
theorem unitSquare_witness :
    IsConvexBody (unitCube 2) ∧
    IsPolytope (unitCube 2) ∧
    IsParallelotope (unitCube 2) ∧
    illuminationNumber (unitCube 2) = 4 := by
  have hPar : HadwigerNoTriple.IsParallelotope (unitCube 2) :=
    HadwigerNoTriple.unitCube_isParallelotope 2
  refine ⟨hPar.isConvexBody, hPar.isPolytope, hPar, ?_⟩
  simpa [illuminationNumber_eq_nt, unitCube_eq_nt] using
    HadwigerNoTriple.unitCube_illuminationNumber (d := 2) (by decide)

/-- Non-degenerate witness for `Theorem 1.1`: the unit square `[0, 1]^2` with vertices `q = (0,0)`
and `y = (1,0)` satisfies all hypotheses of both parts of Theorem 1.1 (with `I(P) = 4 = 2^2`). -/
theorem unitSquare_thm11_hypotheses :
    let P := unitCube 2
    let q : Fin 2 → ℝ := ![0, 0]
    let y : Fin 2 → ℝ := ![1, 0]
    IsConvexBody P ∧ IsPolytope P ∧
    q ∈ P.extremePoints ℝ ∧ y ∈ P.extremePoints ℝ ∧ y ≠ q ∧
    NoLitTriple P (P.extremePoints ℝ \ {q}) := by
  intro P q y
  have hPar : HadwigerNoTriple.IsParallelotope P :=
    HadwigerNoTriple.unitCube_isParallelotope 2
  have hAntip := hPar.extremePoints_pairwise_antipodal (by decide)
  have hvert : ∀ b : Fin 2 → Bool,
      (fun i => if b i then (1 : ℝ) else 0) ∈ P.extremePoints ℝ := by
    intro b
    refine ⟨fun i => by cases hb : b i <;> simp [hb], ?_⟩
    intro x hx y hy hmem
    rcases hmem with ⟨a, c, ha, hc, hac, heq⟩
    funext i
    have hx0 := (hx i).1; have hx1 := (hx i).2
    have hy0 := (hy i).1; have hy1 := (hy i).2
    have hi := congr_fun heq i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    cases hb : b i <;> simp [hb] at hi ⊢ <;> nlinarith
  have hq : q ∈ P.extremePoints ℝ := by
    have := hvert (fun _ => false)
    convert this using 1; funext i; fin_cases i <;> simp [q]
  have hy : y ∈ P.extremePoints ℝ := by
    have := hvert (fun i => if i = 0 then true else false)
    convert this using 1; funext i; fin_cases i <;> simp [y]
  have hyq : y ≠ q := by
    intro h; have := congr_fun h 0; simp [y, q] at this
  refine ⟨hPar.isConvexBody, hPar.isPolytope, hq, hy, hyq, ?_⟩
  intro u a ha b hb c hc hua hub huc
  by_contra hne
  push Not at hne
  have hab : HadwigerNoTriple.AreAntipodal P a b := hAntip.2 a ha.1 b hb.1 hne.1
  exact HadwigerNoTriple.not_areCompatible_of_areAntipodal hab ⟨hne.1, u, hua, hub⟩

/-- Non-degenerate witness with an actual compatible pair and non-empty `C, Q`:
on the unit square `[0, 1]^2`, the two boundary points `p₁ = (1/2, 0)` and `p₂ = (0, 1/2)`
are compatible (illuminated by `(1, 1)`), and `q = (1, 1)` is incompatible with both,
giving a non-degenerate triangle-free family `C = {p₁, p₂}` with `Q = {q}` where `H[C]` has
an edge `{p₁, p₂}` and a perfect matching! -/
theorem unitSquare_compatible_pair_witness :
    let K := unitCube 2
    let p₁ : Fin 2 → ℝ := ![1 / 2, 0]
    let p₂ : Fin 2 → ℝ := ![0, 1 / 2]
    let q : Fin 2 → ℝ := ![1, 1]
    let C : Finset (Fin 2 → ℝ) := {p₁, p₂}
    AreCompatible K p₁ p₂ ∧
    ¬ AreCompatible K p₁ q ∧
    ¬ AreCompatible K p₂ q ∧
    p₁ + p₂ - q ∉ K ∧
    IsTriangleFree (compatGraph K C) ∧
    HasPerfectMatching (unblockedGraph K {q} C) := by
  intro K p₁ p₂ q C
  have hp12 : p₁ ≠ p₂ := by
    intro h; have := congr_fun h 0; norm_num [p₁, p₂] at this
  have hint : ∀ x : Fin 2 → ℝ, x ∈ interior K ↔ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro x
    have hKeq : K = Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) := by
      ext z; simp only [K, unitCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
    rw [hKeq, interior_pi_set Set.finite_univ]
    simp only [Set.mem_pi, Set.mem_univ, forall_const, interior_Icc]
  have hcompat12 : AreCompatible K p₁ p₂ := by
    refine ⟨hp12, ![1, 1], ?_, ?_⟩
    · refine ⟨by intro h; have := congr_fun h 0; norm_num at this, 1 / 4, by norm_num, ?_⟩
      rw [hint]; intro i; fin_cases i <;> norm_num [p₁]
    · refine ⟨by intro h; have := congr_fun h 0; norm_num at this, 1 / 4, by norm_num, ?_⟩
      rw [hint]; intro i; fin_cases i <;> norm_num [p₂]
  have hnot1q : ¬ AreCompatible K p₁ q := by
    rintro ⟨_, u, ⟨_, s1, hs1, h1⟩, ⟨_, s2, hs2, h2⟩⟩
    rw [hint] at h1 h2
    have h1y := (h1 1).1
    have h2y := (h2 1).2
    simp [p₁, q] at h1y h2y
    nlinarith
  have hnot2q : ¬ AreCompatible K p₂ q := by
    rintro ⟨_, u, ⟨_, s1, hs1, h1⟩, ⟨_, s2, hs2, h2⟩⟩
    rw [hint] at h1 h2
    have h1x := (h1 0).1
    have h2x := (h2 0).2
    simp [p₂, q] at h1x h2x
    nlinarith
  have hunblocked : p₁ + p₂ - q ∉ K := by
    intro hmem
    have h0 := (hmem 0).1
    norm_num [p₁, p₂, q] at h0
  have hTF : IsTriangleFree (compatGraph K C) := by
    intro a b c hab hbc hac
    rcases Finset.mem_insert.mp a.2 with ha | ha <;>
    rcases Finset.mem_insert.mp b.2 with hb | hb <;>
    rcases Finset.mem_insert.mp c.2 with hc | hc
    · exact hab.1 (ha.trans hb.symm)
    · exact hab.1 (ha.trans hb.symm)
    · rw [Finset.mem_singleton] at hb
      exact hac.1 (ha.trans hc.symm)
    · rw [Finset.mem_singleton] at hb hc
      exact hbc.1 (hb.trans hc.symm)
    · rw [Finset.mem_singleton] at ha
      exact hbc.1 (hb.trans hc.symm)
    · rw [Finset.mem_singleton] at ha hc
      exact hac.1 (ha.trans hc.symm)
    · rw [Finset.mem_singleton] at ha hb
      exact hab.1 (ha.trans hb.symm)
    · rw [Finset.mem_singleton] at ha hb hc
      exact hab.1 (ha.trans hb.symm)
  have hPM : HasPerfectMatching (unblockedGraph K {q} C) := by
    let v1 : C := ⟨p₁, by simp [C]⟩
    let v2 : C := ⟨p₂, by simp [C]⟩
    refine ⟨{s(v1, v2)}, ⟨?_, ?_⟩, ?_⟩
    · intro e he
      rw [Finset.mem_singleton] at he
      subst he
      show (unblockedGraph K {q} C).Adj v1 v2
      refine ⟨hcompat12, ?_⟩
      intro r hr; rw [Finset.mem_singleton] at hr; subst hr; exact hunblocked
    · intro e1 he1 e2 he2 hne
      rw [Finset.mem_singleton] at he1 he2
      exact absurd (he1.trans he2.symm) hne
    · intro v
      refine ⟨s(v1, v2), Finset.mem_singleton_self _, ?_⟩
      rcases Finset.mem_insert.mp v.2 with hv | hv
      · have : v = v1 := Subtype.ext hv
        subst this; simp
      · rw [Finset.mem_singleton] at hv
        have : v = v2 := Subtype.ext hv
        subst this; simp
  exact ⟨hcompat12, hnot1q, hnot2q, hunblocked, hTF, hPM⟩

end HadwigerCommonVertex.Examples
