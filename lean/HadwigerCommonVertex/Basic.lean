-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerCommonVertex.Defs
public import HadwigerNoTriple.UniformGap

/-!
# Basic Lemmas and Definitional Bridge to `HadwigerNoTriple`

Provides:
- Definitional bridge lemmas connecting `HadwigerCommonVertex` geometry/measure definitions to
  `HadwigerNoTriple` (from Goel, `doi:10.5281/zenodo.25725662`, Lean `v4.37.1`), giving immediate
  standard-foundation access to `[D]` Theorem 1.1 and Danzer–Grünbaum `[DG]` Satz II.
- Normalized affine functionals on convex bodies `K ⊆ ℝ^d` (`f(K) = [0, 1]`, `f(int K) = (0, 1)`),
  compatibility via open translate intersections `U + i` and `U + j`, and antipodality separation.
- Basic properties of `minLights`, `compatGraph`, `unblockedGraph`, `oddComponentsCount`, and
  `translateEnvelope`.
-/

open MeasureTheory Set Finset
open scoped Pointwise ENNReal Classical

@[expose] public section

namespace HadwigerCommonVertex

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isConvexBody_iff_nt {K : Set E} :
    IsConvexBody K ↔ HadwigerNoTriple.IsConvexBody K := Iff.rfl

theorem illuminates_iff_nt {K : Set E} {u x : E} :
    Illuminates K u x ↔ HadwigerNoTriple.Illuminates K u x := Iff.rfl

theorem illuminatesSet_iff_nt {K : Set E} {U : Finset E} {X : Set E} :
    IlluminatesSet K U X ↔ HadwigerNoTriple.IlluminatesSet K U X := Iff.rfl

theorem minLights_eq_nt (K X : Set E) :
    minLights K X = HadwigerNoTriple.minLights K X := rfl

theorem illuminationNumber_eq_nt (K : Set E) :
    illuminationNumber K = HadwigerNoTriple.illuminationNumber K := rfl

theorem isLitSet_iff_nt {K T : Set E} :
    IsLitSet K T ↔ HadwigerNoTriple.IsLitSet K T := Iff.rfl

theorem areCompatible_iff_nt {K : Set E} {x y : E} :
    AreCompatible K x y ↔ HadwigerNoTriple.AreCompatible K x y := Iff.rfl

theorem areAntipodal_iff_nt {K : Set E} {x y : E} :
    AreAntipodal K x y ↔ HadwigerNoTriple.AreAntipodal K x y := Iff.rfl

theorem noLitTriple_iff_nt {K X : Set E} :
    NoLitTriple K X ↔ HadwigerNoTriple.NoLitTriple K X := Iff.rfl

theorem isPolytope_iff_nt {K : Set E} :
    IsPolytope K ↔ HadwigerNoTriple.IsPolytope K := Iff.rfl

theorem unitCube_eq_nt (d : ℕ) :
    unitCube d = HadwigerNoTriple.unitCube d := rfl

theorem isParallelotope_iff_nt {d : ℕ} {K : Set (Fin d → ℝ)} :
    IsParallelotope K ↔ HadwigerNoTriple.IsParallelotope K := Iff.rfl

theorem translateMeasure_eq_nt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (x : E) :
    translateMeasure μ x = HadwigerNoTriple.translateMeasure μ x := rfl

theorem translateEnvelope_eq_nt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (Y : Set E) :
    translateEnvelope μ Y = HadwigerNoTriple.translateEnvelope μ Y := rfl

end Bridge

section GeometryBasics

variable {d : ℕ}

/-- A normalized affine functional on a convex body `K`: affine map `f : E →ᵃ[ℝ] ℝ`
satisfying `f(x) ∈ [0, 1]` for `x ∈ K`, `f(u) ∈ (0, 1)` for `u ∈ interior K`,
`f(i) = 1`, and `f(j) = 0`. -/
def IsNormalizedAffine (K : Set (Fin d → ℝ)) (f : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (i j : Fin d → ℝ) : Prop :=
  (∀ x ∈ K, 0 ≤ f x ∧ f x ≤ 1) ∧
  (∀ u ∈ interior K, 0 < f u ∧ f u < 1) ∧
  f i = 1 ∧ f j = 0

/-- For a convex body `K`, two boundary points `i, j ∈ ∂K` are compatible iff
`(interior K + i) ∩ (interior K + j)` is nonempty. -/
theorem areCompatible_iff_inter_interior_nonempty {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {i j : Fin d → ℝ} (hi : i ∈ frontier K) (hj : j ∈ frontier K)
    (hij : i ≠ j) :
    AreCompatible K i j ↔ ((interior K + {i}) ∩ (interior K + {j})).Nonempty := by
  have h := HadwigerNoTriple.areCompatible_iff_inter_interior_nonempty hK
    (HadwigerNoTriple.IsConvexBody.frontier_subset hK hi)
    (HadwigerNoTriple.IsConvexBody.frontier_subset hK hj) hij
  rw [areCompatible_iff_nt]
  simpa [Set.add_singleton, Set.image_add_right] using h

/-- Distinct incompatible boundary points of a convex body possess a normalized affine
functional with `f(i) = 1` and `f(j) = 0`. -/
theorem exists_normalizedAffine_of_not_areCompatible {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {i j : Fin d → ℝ}
    (hi : i ∈ frontier K) (hj : j ∈ frontier K) (hij : i ≠ j)
    (hincompat : ¬ AreCompatible K i j) :
    ∃ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ, IsNormalizedAffine K f i j := by
  have hanti : HadwigerNoTriple.AreAntipodal K j i :=
    (HadwigerNoTriple.not_areCompatible_iff_areAntipodal hK hj hi hij.symm).mp
      (fun h => hincompat ⟨hij, let ⟨u, hu1, hu2⟩ := h.2; ⟨u, hu2, hu1⟩⟩)
  rcases hanti with ⟨_, _, ℓ, hlt, hbound⟩
  have hpos : 0 < ℓ i - ℓ j := sub_pos.mpr hlt
  let c : ℝ := (ℓ i - ℓ j)⁻¹
  have hc : 0 < c := inv_pos.mpr hpos
  let f : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
    { toFun := fun x => c * (ℓ x - ℓ j)
      linear := c • ℓ
      map_vadd' := fun p v => by
        simp only [vadd_eq_add, map_add, LinearMap.smul_apply, smul_eq_mul]
        ring }
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have ⟨h1, h2⟩ := hbound x hx
    refine ⟨mul_nonneg hc.le (sub_nonneg.mpr h1), ?_⟩
    have hle : ℓ x - ℓ j ≤ ℓ i - ℓ j := sub_le_sub_right h2 (ℓ j)
    calc c * (ℓ x - ℓ j) ≤ c * (ℓ i - ℓ j) := mul_le_mul_of_nonneg_left hle hc.le
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · intro u hu
    have huK : u ∈ K := interior_subset hu
    have hcont : Continuous ℓ := ℓ.continuous_of_finiteDimensional
    have hne : ℓ ≠ 0 := by
      intro h0
      rw [h0] at hlt
      simp at hlt
    -- Since `u ∈ interior K`, an open ball around `u` lies in `K`, and `ℓ ≠ 0` varies strictly on it.
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
    obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (LinearMap.ext hall)
    have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr (fun h0 => hv (by simp [h0]))
    let w := (ε / (2 * ‖v‖)) • v
    have hw_norm : ‖w‖ < ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε (mul_pos two_pos hv_norm))]
      have : ε / (2 * ‖v‖) * ‖v‖ = ε / 2 := by field_simp
      rw [this]
      linarith
    have huw1 : u + w ∈ K := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hw_norm))
    have huw2 : u - w ∈ K := interior_subset (hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hw_norm))
    have hlw : ℓ w ≠ 0 := by
      simp only [w, map_smul, smul_eq_mul]
      exact mul_ne_zero (div_pos hε (mul_pos two_pos hv_norm)).ne' hv
    have h1 := hbound (u + w) huw1
    have h2 := hbound (u - w) huw2
    rw [map_add] at h1
    rw [map_sub] at h2
    have hlt_lo : ℓ j < ℓ u := by
      rcases lt_or_gt_of_ne hlw with hneg | hposw
      · linarith [h1.1]
      · linarith [h2.1]
    have hlt_hi : ℓ u < ℓ i := by
      rcases lt_or_gt_of_ne hlw with hneg | hposw
      · linarith [h2.2]
      · linarith [h1.2]
    refine ⟨mul_pos hc (sub_pos.mpr hlt_lo), ?_⟩
    have hlt' : ℓ u - ℓ j < ℓ i - ℓ j := sub_lt_sub_right hlt_hi (ℓ j)
    calc c * (ℓ u - ℓ j) < c * (ℓ i - ℓ j) := mul_lt_mul_of_pos_left hlt' hc
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · show c * (ℓ i - ℓ j) = 1
    exact inv_mul_cancel₀ hpos.ne'
  · show c * (ℓ j - ℓ j) = 0
    simp

/-- Normalized Lebesgue probability measure on `interior K` achieves `V_μ(Z) = volRatio K Z ≤ 2^d`
and has full interior support on `K`. -/
theorem exists_lebesgue_prob_measure {K : Set (Fin d → ℝ)} (hK : IsConvexBody K) :
    ∃ μ : Measure (Fin d → ℝ),
      IsProbabilityMeasure μ ∧
      μ (interior K) = 1 ∧
      HasFullInteriorSupport K μ ∧
      ∀ Z : Finset (Fin d → ℝ), (Z : Set (Fin d → ℝ)) ⊆ frontier K →
        translateEnvelope μ (Z : Set (Fin d → ℝ)) = HadwigerNoTriple.volRatio K (Z : Set (Fin d → ℝ)) ∧
        translateEnvelope μ (Z : Set (Fin d → ℝ)) ≤ (2 : ℝ) ^ d := by
  let c : ℝ≥0∞ := (volume K)⁻¹
  let μ : Measure (Fin d → ℝ) := c • volume.restrict (interior K)
  have hvol_pos : 0 < volume K := HadwigerNoTriple.IsConvexBody.volume_pos hK
  have hvol_lt_top : volume K < ⊤ := HadwigerNoTriple.IsConvexBody.volume_lt_top hK
  have hvol_int : volume (interior K) = volume K := HadwigerNoTriple.IsConvexBody.volume_interior_eq hK
  have hμ_univ : μ Set.univ = 1 := by
    simp [μ, c, hvol_int, ENNReal.inv_mul_cancel hvol_pos.ne' hvol_lt_top.ne]
  have : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hμ_int : μ (interior K) = 1 := by
    simp [μ, c, Measure.restrict_apply isOpen_interior.measurableSet, hvol_int,
      ENNReal.inv_mul_cancel hvol_pos.ne' hvol_lt_top.ne]
  have hμ_supp : HasFullInteriorSupport K μ := by
    intro Ω hΩopen hΩsub hΩne
    simp only [μ, c, smul_apply, smul_eq_mul,
      Measure.restrict_apply hΩopen.measurableSet, Set.inter_eq_left.mpr hΩsub]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hvol_lt_top.ne)
      (hΩopen.measure_pos volume hΩne).ne'
  refine ⟨μ, inferInstance, hμ_int, hμ_supp, fun Z hZ => ?_⟩
  have hvol_img_add : ∀ (v : Fin d → ℝ) (s : Set (Fin d → ℝ)),
      volume ((fun t => t + v) '' s) = volume s := by
    intro v s
    have hpre : (fun t => t + v) '' s = (fun t => t + (-v)) ⁻¹' s := by
      ext z; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨t, ht, rfl⟩; simpa using ht
      · intro hz; exact ⟨z + (-v), hz, by abel⟩
    rw [hpre, measure_preimage_add_right]
  have htr : ∀ x : Fin d → ℝ,
      translateMeasure μ x = c • volume.restrict ((fun t => t + x) '' interior K) := by
    intro x
    ext s hs
    have hcont : Continuous (fun t : Fin d → ℝ => t + x) := continuous_id.add continuous_const
    rw [translateMeasure, Measure.map_apply hcont.measurable hs]
    simp only [μ, smul_apply, smul_eq_mul, Measure.restrict_apply (hs.preimage hcont.measurable),
      Measure.restrict_apply hs]
    congr 1
    have hpre : (fun t => t + x) ⁻¹' s ∩ interior K =
        (fun t => t + (-x)) '' (s ∩ (fun t => t + x) '' interior K) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨ht1, ht2⟩; exact ⟨t + x, ⟨ht1, ⟨t, ht2, rfl⟩⟩, by abel⟩
      · rintro ⟨u, ⟨hu1, ⟨t', ht', rfl⟩⟩, htu⟩
        have : t' = t := by simpa using htu
        subst this; exact ⟨hu1, ht'⟩
    rw [hpre, hvol_img_add]
  have h_enn : sInf {r : ℝ≥0∞ | ∃ ν : Measure (Fin d → ℝ),
      (∀ x ∈ (Z : Set (Fin d → ℝ)), translateMeasure μ x ≤ ν) ∧ ν Set.univ = r} =
      c * volume (interior K + (Z : Set (Fin d → ℝ))) := by
    have hunion : interior K + (Z : Set (Fin d → ℝ)) = ⋃ x ∈ Z, (fun t => t + x) '' interior K := by
      ext z
      simp only [Set.mem_add, Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨k, hk, x, hx, rfl⟩; exact ⟨x, hx, k, hk, rfl⟩
      · rintro ⟨x, hx, k, hk, rfl⟩; exact ⟨k, hk, x, hx, rfl⟩
    apply le_antisymm
    · refine sInf_le ⟨c • volume.restrict (interior K + (Z : Set (Fin d → ℝ))), fun x hx => ?_, ?_⟩
      · rw [htr x]
        refine Measure.le_iff'.mpr fun s => ?_
        simp only [smul_apply, smul_eq_mul]
        refine mul_le_mul_right (Measure.restrict_mono ?_ le_rfl s) c
        rw [hunion]
        exact Set.subset_biUnion_of_mem (u := fun y => (fun t => t + y) '' interior K)
          (Finset.mem_coe.mp hx)
      · simp
    · refine le_sInf ?_
      rintro r ⟨ν, hν, rfl⟩
      have hle_union : ∀ S : Finset (Fin d → ℝ), (∀ x ∈ S, translateMeasure μ x ≤ ν) →
          c * volume (⋃ x ∈ S, (fun t => t + x) '' interior K) ≤
            ν (⋃ x ∈ S, (fun t => t + x) '' interior K) := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          have hS' : ∀ x ∈ S, translateMeasure μ x ≤ ν := fun x hx =>
            hS x (Finset.mem_insert_of_mem hx)
          have hA_meas : MeasurableSet ((fun t => t + a) '' interior K) :=
            ((Homeomorph.addRight a).isOpenMap _ isOpen_interior).measurableSet
          have hB_meas : MeasurableSet (⋃ x ∈ S, (fun t => t + x) '' interior K) :=
            Finset.measurableSet_biUnion S fun x _ =>
              ((Homeomorph.addRight x).isOpenMap _ isOpen_interior).measurableSet
          let A := (fun t => t + a) '' interior K
          let B := ⋃ x ∈ S, (fun t => t + x) '' interior K
          have hEq : (⋃ x ∈ insert a S, (fun t => t + x) '' interior K) = (A \ B) ∪ B := by
            rw [Finset.set_biUnion_insert, Set.sdiff_union_self]
          rw [hEq, measure_union disjoint_sdiff_left hB_meas,
            measure_union disjoint_sdiff_left hB_meas, mul_add]
          refine add_le_add ?_ (ih hS')
          have h1 := hS a (Finset.mem_insert_self _ _) (A \ B)
          rw [htr a, smul_apply, smul_eq_mul, Measure.restrict_apply (hA_meas.diff hB_meas),
            Set.inter_eq_left.mpr Set.sdiff_subset] at h1
          exact h1
      rw [hunion]
      exact (hle_union Z (fun x hx => hν x hx)).trans (measure_mono (Set.subset_univ _))
  have hvol_eq : volume (interior K + (Z : Set (Fin d → ℝ))) = volume (K + (Z : Set (Fin d → ℝ))) := by
    apply le_antisymm
    · exact measure_mono (Set.add_subset_add interior_subset Set.Subset.rfl)
    · have hsub : K + (Z : Set (Fin d → ℝ)) ⊆ (interior K + (Z : Set (Fin d → ℝ))) ∪
          ⋃ x ∈ Z, (fun t => t + x) '' frontier K := by
        intro z hz
        obtain ⟨k, hk, x, hx, rfl⟩ := Set.mem_add.mp hz
        by_cases hki : k ∈ interior K
        · exact Or.inl (Set.add_mem_add hki hx)
        · refine Or.inr (Set.mem_biUnion hx ⟨k, ?_, rfl⟩)
          rw [HadwigerNoTriple.IsConvexBody.frontier_eq_sdiff hK]; exact ⟨hk, hki⟩
      have hnull : volume (⋃ x ∈ Z, (fun t => t + x) '' frontier K) = 0 := by
        refine (measure_biUnion_null_iff Z.countable_toSet).mpr fun x _ => ?_
        rw [hvol_img_add, HadwigerNoTriple.IsConvexBody.volume_frontier_zero hK]
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
  have hEq : translateEnvelope μ (Z : Set (Fin d → ℝ)) =
      HadwigerNoTriple.volRatio K (Z : Set (Fin d → ℝ)) := by
    unfold translateEnvelope HadwigerNoTriple.volRatio
    rw [h_enn, hvol_eq, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
  refine ⟨hEq, ?_⟩
  rw [hEq]
  exact HadwigerNoTriple.volRatio_le_two_pow hK
    (hZ.trans (HadwigerNoTriple.IsConvexBody.frontier_subset hK))

end GeometryBasics

end HadwigerCommonVertex
