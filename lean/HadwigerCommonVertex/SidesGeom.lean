-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerCommonVertex.Patches

/-!
# Section 5.1: Short Partners, Eligibility, Double Targets, and Affine Squares (Lemma 5.2)

Proves Lemma 5.2 (`\label{lem:geom-sides}`) of version 1 of the paper:
1. `shortPartner_unique` & `reciprocal_imp_shortPartner`: short pairs form a matching, and every
   reciprocal `2`-cycle `i ↔ j` in `D_F(t)` is a short pair.
2. `double_target_eq` & `double_target_half_bound`: an inactive label `y` serving both a start
   extension (at `a`) and an end extension (at `b`) on a cycle with `a, b` separated by two arrows
   on one side (e.g. a pentagon) must satisfy `a = b`, and `f(y) > 1/2` for every normalized `f`
   with `f(a) = 1`, `f(z) = 0` (`z ≠ a` a `G`-neighbor of `y`).
3. `affine_square_exclusion`: no two charged `2`-vertex paths at `t` can have originating
   segments `s₁ → u₁ → s₂` (charging `s₁ → u₁`) and `s₁ → u₂ → s₂` (charging `u₂ → s₂`)
   with `u₁ ≠ u₂, s₁ ≠ s₂`.
4. `converse_crossing_upgrade_bound`: `m ≥ 1` charged pairs whose `2m` nonadjacent flanks have
   all but at most one on those `m` pairs satisfy `m ≥ 4`.
5. `IsEligibleLocalComp`: definition of an eligible local component on a side `X`.
6. `lemma_biased_patch`: the `c`-biased exclusive patch near `(1 - ε) i + ε c` used in §5.4 Step 2.
-/

open MeasureTheory Set Finset
open scoped Pointwise Classical

@[expose] public section

namespace HadwigerCommonVertex.SidesGeom

open HadwigerCommonVertex.MidpointRoles
open HadwigerCommonVertex.Patches

variable {d : ℕ}

private lemma affine_map_add_sub (f : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x y z : Fin d → ℝ) :
    f (x + y - z) = f x + f y - f z := by
  have h1 : x + y - z = (y - z) +ᵥ x := by simp [vadd_eq_add]; abel
  have h2 : y = (y - z) +ᵥ z := by simp [vadd_eq_add]
  rw [h1, f.map_vadd]
  have h3 : f.linear (y - z) = f y - f z := by
    have := congrArg f h2
    rw [f.map_vadd] at this
    simp only [vadd_eq_add] at this
    linarith
  simp only [vadd_eq_add, h3]
  ring

private lemma affine_map_add_smul_sub (f : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x y z : Fin d → ℝ) (c : ℝ) :
    f (x + c • (y - z)) = f x + c * (f y - f z) := by
  have h1 : x + c • (y - z) = (c • (y - z)) +ᵥ x := by simp [vadd_eq_add]; abel
  have h2 : y = (y - z) +ᵥ z := by simp [vadd_eq_add]
  have h3 : f.linear (y - z) = f y - f z := by
    have := congrArg f h2
    rw [f.map_vadd] at this
    simp only [vadd_eq_add] at this
    linarith
  rw [h1, f.map_vadd, map_smul, smul_eq_mul, h3]
  simp only [vadd_eq_add]
  ring

private lemma affine_linear_sub (f : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (y z : Fin d → ℝ) :
    f.linear (y - z) = f y - f z := by
  have h2 : y = (y - z) +ᵥ z := by simp [vadd_eq_add]
  have := congrArg f h2
  rw [f.map_vadd] at this
  simp only [vadd_eq_add] at this
  linarith

private lemma frontier_not_mem_interior {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {x : Fin d → ℝ} (hx : x ∈ frontier K) : x ∉ interior K := by
  rw [HadwigerNoTriple.IsConvexBody.frontier_eq_sdiff hK] at hx
  exact hx.2

private lemma frontier_mem_body {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {x : Fin d → ℝ} (hx : x ∈ frontier K) : x ∈ K :=
  HadwigerNoTriple.IsConvexBody.frontier_subset hK hx

private lemma midpoint_mem_interior {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {u v : Fin d → ℝ} (hu : u ∈ interior K) (hv : v ∈ interior K) :
    (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v ∈ interior K :=
  hK.1.interior hu hv (by norm_num) (by norm_num) (by norm_num)

/-- `j ∈ C \ {i}` is a short partner of `i ∈ C` if `2 • (i - j) ∈ U - U`. -/
def IsShortPartner (K : Set (Fin d → ℝ)) (i j : Fin d → ℝ) : Prop :=
  j ≠ i ∧ ∃ u₁ ∈ interior K, ∃ u₂ ∈ interior K, (2 : ℝ) • (i - j) = u₁ - u₂

/-- **Lemma 5.2(1a) (`\label{lem:geom-sides}`):** Short pairs form a matching: each `i ∈ C` has
at most one short partner in `C` when `G[C]` is triangle-free. -/
theorem shortPartner_unique (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C : Finset (Fin d → ℝ)}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hTF : IsTriangleFree (compatGraph K C))
    {i j k : Fin d → ℝ} (hi : i ∈ C) (hj : j ∈ C) (hk : k ∈ C)
    (hij : IsShortPartner K i j) (hik : IsShortPartner K i k) :
    j = k := by
  by_contra hjk
  rcases hij with ⟨hji, u₁, hu₁, u₂, hu₂, hEq1⟩
  rcases hik with ⟨hki, u₃, hu₃, u₄, hu₄, hEq2⟩
  let w : Fin d → ℝ := (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₃
  have hw : w ∈ interior K := midpoint_mem_interior hK hu₁ hu₃
  have hwi : w - i ≠ 0 := by
    intro h0
    have : w = i := sub_eq_zero.mp h0
    exact frontier_not_mem_interior hK (hC hi) (this ▸ hw)
  have hji_eq : j - i = (1 / 2 : ℝ) • (u₂ - u₁) := by
    have : (2 : ℝ) • (j - i) = u₂ - u₁ := by
      have hneg := congrArg Neg.neg hEq1
      rw [← smul_neg, neg_sub, neg_sub] at hneg
      exact hneg
    rw [← this, smul_smul]; norm_num
  have hki_eq : k - i = (1 / 2 : ℝ) • (u₄ - u₃) := by
    have : (2 : ℝ) • (k - i) = u₄ - u₃ := by
      have hneg := congrArg Neg.neg hEq2
      rw [← smul_neg, neg_sub, neg_sub] at hneg
      exact hneg
    rw [← this, smul_smul]; norm_num
  have hli : Illuminates K (w - i) i := ⟨hwi, 1, one_pos, by simpa using hw⟩
  have hlj : Illuminates K (w - i) j := by
    refine ⟨hwi, 1, one_pos, ?_⟩
    have hcalc : j + (1 : ℝ) • (w - i) = (1 / 2 : ℝ) • u₂ + (1 / 2 : ℝ) • u₃ := by
      calc j + (1 : ℝ) • (w - i) = w + (j - i) := by simp; abel
        _ = (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₃ + (1 / 2 : ℝ) • (u₂ - u₁) := by rw [hji_eq]
        _ = (1 / 2 : ℝ) • u₂ + (1 / 2 : ℝ) • u₃ := by
            rw [smul_sub]; abel
    rw [hcalc]
    exact midpoint_mem_interior hK hu₂ hu₃
  have hlk : Illuminates K (w - i) k := by
    refine ⟨hwi, 1, one_pos, ?_⟩
    have hcalc : k + (1 : ℝ) • (w - i) = (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₄ := by
      calc k + (1 : ℝ) • (w - i) = w + (k - i) := by simp; abel
        _ = (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₃ + (1 / 2 : ℝ) • (u₄ - u₃) := by rw [hki_eq]
        _ = (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₄ := by
            rw [smul_sub]; abel
    rw [hcalc]
    exact midpoint_mem_interior hK hu₁ hu₄
  have hadj_ij : (compatGraph K C).Adj ⟨i, hi⟩ ⟨j, hj⟩ := ⟨hji.symm, w - i, hli, hlj⟩
  have hadj_jk : (compatGraph K C).Adj ⟨j, hj⟩ ⟨k, hk⟩ := ⟨hjk, w - i, hlj, hlk⟩
  have hadj_ik : (compatGraph K C).Adj ⟨i, hi⟩ ⟨k, hk⟩ := ⟨hki.symm, w - i, hli, hlk⟩
  exact hTF ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hadj_ij hadj_jk hadj_ik

/-- **Lemma 5.2(1b):** Every reciprocal `2`-cycle `i ↔ j` in `D_F(t)` is a short pair. -/
theorem reciprocal_imp_shortPartner (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Q A F : Finset (Fin d → ℝ)}
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    {t i j : Fin d → ℝ} (ht : t ∈ F)
    (h1 : shiftArrow K Q A F t i j) (h2 : shiftArrow K Q A F t j i) :
    IsShortPartner K i j := by
  rcases h1 with ⟨_, _, hji, s₁, hs₁, _, heq₁⟩
  rcases h2 with ⟨_, _, _, s₂, hs₂, _, heq₂⟩
  refine ⟨hji, s₂, hF hs₂, s₁, hF hs₁, ?_⟩
  have hsub : (t + i) - (t + j) = (s₂ + j) - (s₁ + i) := by rw [heq₁, heq₂]
  have h2ij : (2 : ℝ) • (i - j) = (i - j) + (i - j) := by rw [two_smul]
  rw [h2ij]
  have : i - j = s₂ - s₁ + j - i := by
    calc i - j = (t + i) - (t + j) := by abel
      _ = (s₂ + j) - (s₁ + i) := hsub
      _ = s₂ - s₁ + j - i := by abel
  calc (i - j) + (i - j) = (s₂ - s₁ + j - i) + (i - j) := by rw [this]
    _ = s₂ - s₁ := by abel

/-- **Lemma 5.2(2a) (`\label{lem:geom-sides}`):** Double-target collapse: if `y ∈ I_A(t)`
supplies a start extension at `a` (on a cycle arrow `a → succA`) and an end extension at `b`
(on a cycle arrow `predB → b`) where either `a → v → b` or `b → v → a` occurs in `D_F(t)`,
then `a = b`. -/
theorem double_target_eq (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Q C A F : Finset (Fin d → ℝ)}
    (hQ : (Q : Set (Fin d → ℝ)) ⊆ frontier K)
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hDisj : Disjoint Q C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hAC : A ⊆ C) (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    {t y a b v : Fin d → ℝ} (ht : t ∈ F) (hy : y ∈ A) (ha : a ∈ A) (hb : b ∈ A) (hv : v ∈ A)
    (hya : AreCompatible K y a) (hyb : AreCompatible K y b)
    -- Start extension at `a` with terminal reversal `s₁ = t + l₁(succA - a)` and `a → y` at `s₁`
    {l₁ : ℕ} (hl₁ : 1 ≤ l₁) {succA : Fin d → ℝ} (hsuccA : succA ∈ K)
    (hs₁ : t + (l₁ : ℝ) • (succA - a) ∈ F)
    (hstart : t + (l₁ : ℝ) • (succA - a) + y - a ∈ interior K)
    -- End extension at `b` with terminal reversal `s₂ = t + l₂(b - predB)` and `y → b` at `s₂`
    {l₂ : ℕ} (hl₂ : 1 ≤ l₂) {predB : Fin d → ℝ}
    (hs₂ : t + (l₂ : ℝ) • (b - predB) ∈ F)
    (hend : t + (l₂ : ℝ) • (b - predB) + b - y ∈ interior K)
    -- Two-arrow separation on one side: either `a → v → b` or `b → v → a`
    (hsep : (succA = v ∧ predB = v) ∨
      (shiftArrow K Q A F t b v ∧ shiftArrow K Q A F t v a ∧
       Illuminates K (t - y) b)) :
    a = b := by
  by_contra hab
  have hnot_ab : ¬ AreCompatible K a b := fun h =>
    hTF ⟨y, hAC hy⟩ ⟨a, hAC ha⟩ ⟨b, hAC hb⟩ hya h hyb
  obtain ⟨f, hf⟩ := exists_normalizedAffine_of_not_areCompatible hK
    (hC (hAC ha)) (hC (hAC hb)) hab hnot_ab
  rcases hf with ⟨hfK, hfU, hfa, hfb⟩
  have hft : 0 < f t ∧ f t < 1 := hfU t (hF ht)
  have hfv : 0 ≤ f v ∧ f v ≤ 1 := hfK v (frontier_mem_body hK (hC (hAC hv)))
  have hfstart : 0 < f (t + (l₁ : ℝ) • (succA - a) + y - a) := (hfU _ hstart).1
  rw [affine_map_add_sub, affine_map_add_smul_sub, hfa] at hfstart
  have hl1_ge : (1 : ℝ) ≤ (l₁ : ℝ) := by exact_mod_cast hl₁
  have hl2_ge : (1 : ℝ) ≤ (l₂ : ℝ) := by exact_mod_cast hl₂
  rcases hsep with ⟨hsv, hpv⟩ | ⟨hbv, hva, hlitb⟩
  · rw [hsv] at hfstart
    rw [hpv] at hend
    have hfend : 0 < f (t + (l₂ : ℝ) • (b - v) + b - y) := (hfU _ hend).1
    rw [affine_map_add_sub, affine_map_add_smul_sub, hfb] at hfend
    have h1 : (l₁ : ℝ) * (f v - 1) ≤ f v - 1 := by nlinarith [hfv.2]
    have h2 : (l₂ : ℝ) * (0 - f v) ≤ -f v := by nlinarith [hfv.1]
    linarith
  · have hsucc_le : f succA ≤ 1 := (hfK succA hsuccA).2
    have h1 : (l₁ : ℝ) * (f succA - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hty_gt : 1 < f t + f y := by linarith
    rcases hlitb with ⟨_, s, hspos, hsb⟩
    have hfsb : 0 < f (b + s • (t - y)) := (hfU _ hsb).1
    rw [affine_map_add_smul_sub, hfb] at hfsb
    have hty_diff : f y < f t := by nlinarith
    rcases hbv with ⟨_, _, _, sbv, hsbv, _, heq_bv⟩
    rcases hva with ⟨_, _, _, sva, hsva, _, heq_va⟩
    have hfsbv : f sbv < 1 := (hfU sbv (hF hsbv)).2
    have hfsva : f sva < 1 := (hfU sva (hF hsva)).2
    have hbv_eq : f t + f v = f sbv + f b := by
      have hsub : sbv = t + v - b := by
        calc sbv = (sbv + b) - b := by abel
          _ = t + v - b := by rw [heq_bv]
      have := congrArg f hsub
      rw [affine_map_add_sub] at this
      linarith
    have hva_eq : f t + f a = f sva + f v := by
      have hsub : sva = t + a - v := by
        calc sva = (sva + v) - v := by abel
          _ = t + a - v := by rw [heq_va]
      have := congrArg f hsub
      rw [affine_map_add_sub] at this
      linarith
    linarith

/-- **Lemma 5.2(2b):** When `y` has double target `a` at `t` (both `Illuminates K (t - y) a`
and `1 < f t + f y` for every normalized `f` at `a`), then for every `G`-neighbor `z ≠ a` of
`y` and every normalized affine `f` with `f(a) = 1, f(z) = 0`, we have `1 / 2 < f y`;
consequently `z` cannot be a double target of `y` at any input and `z` cannot be a short partner
of `y`. -/
theorem double_target_half_bound (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C : Finset (Fin d → ℝ)}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hTF : IsTriangleFree (compatGraph K C))
    {t y a z : Fin d → ℝ} (ht : t ∈ interior K)
    (hy : y ∈ C) (ha : a ∈ C) (hz : z ∈ C)
    (hya : AreCompatible K y a) (hyz : AreCompatible K y z) (haz : a ≠ z)
    (hend : Illuminates K (t - y) a)
    (hstart : ∀ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ, (∃ w, IsNormalizedAffine K f a w) → 1 < f t + f y) :
    (∀ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ, IsNormalizedAffine K f a z → (1 : ℝ) / 2 < f y) ∧
    ¬ IsShortPartner K y z ∧
    ¬ (∃ t' ∈ interior K, Illuminates K (t' - y) z ∧
        ∀ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ, (∃ w, IsNormalizedAffine K f z w) → 1 < f t' + f y) := by
  have hhalf : ∀ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ, IsNormalizedAffine K f a z → (1 : ℝ) / 2 < f y := by
    intro f hf
    have h1 : 1 < f t + f y := hstart f ⟨z, hf⟩
    rcases hend with ⟨_, s, hspos, hsa⟩
    have h2 : f (a + s • (t - y)) < 1 := (hf.2.1 _ hsa).2
    rw [affine_map_add_smul_sub, hf.2.2.1] at h2
    have hty : f t < f y := by nlinarith
    linarith
  have hnot_az : ¬ AreCompatible K a z := fun h =>
    hTF ⟨y, hy⟩ ⟨a, ha⟩ ⟨z, hz⟩ hya h hyz
  obtain ⟨f0, hf0⟩ := exists_normalizedAffine_of_not_areCompatible hK
    (hC ha) (hC hz) haz hnot_az
  have hf0y : (1 : ℝ) / 2 < f0 y := hhalf f0 hf0
  refine ⟨hhalf, ?_, ?_⟩
  · rintro ⟨_, u₁, hu₁, u₂, hu₂, hEq⟩
    have hlin := congrArg f0.linear hEq
    rw [map_smul, smul_eq_mul, affine_linear_sub, affine_linear_sub, hf0.2.2.2] at hlin
    have hu1_lt : f0 u₁ < 1 := (hf0.2.1 u₁ hu₁).2
    have hu2_gt : 0 < f0 u₂ := (hf0.2.1 u₂ hu₂).1
    linarith
  · rintro ⟨t', ht', hend', hstart'⟩
    let g : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
      { toFun := fun x => 1 - f0 x
        linear := -f0.linear
        map_vadd' := fun p v => by
          simp only [vadd_eq_add, LinearMap.neg_apply]
          have := f0.map_vadd p v
          simp only [vadd_eq_add] at this
          linarith }
    have hg : IsNormalizedAffine K g z a := by
      refine ⟨fun x hx => ?_, fun u hu => ?_, ?_, ?_⟩
      · have := hf0.1 x hx; show 0 ≤ 1 - f0 x ∧ 1 - f0 x ≤ 1; constructor <;> linarith
      · have := hf0.2.1 u hu; show 0 < 1 - f0 u ∧ 1 - f0 u < 1; constructor <;> linarith
      · show 1 - f0 z = 1; rw [hf0.2.2.2]; ring
      · show 1 - f0 a = 0; rw [hf0.2.2.1]; ring
    have h1 : 1 < g t' + g y := hstart' g ⟨a, hg⟩
    rcases hend' with ⟨_, s, hspos, hsz⟩
    have h2 : g (z + s • (t' - y)) < 1 := (hg.2.1 _ hsz).2
    rw [affine_map_add_smul_sub, hg.2.2.1] at h2
    have hgy : (1 : ℝ) / 2 < g y := by nlinarith
    have hgy_eq : g y = 1 - f0 y := rfl
    linarith

/-- **Lemma 5.2(3) (`\label{lem:geom-sides}`):** Affine square exclusion. -/
theorem affine_square_exclusion (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C : Finset (Fin d → ℝ)}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hTF : IsTriangleFree (compatGraph K C))
    {t s₁ s₂ u₁ u₂ : Fin d → ℝ} (ht : t ∈ interior K)
    (hs₁ : s₁ ∈ C) (hs₂ : s₂ ∈ C) (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C)
    (hu : u₁ ≠ u₂) (hs : s₁ ≠ s₂)
    (h1 : AreCompatible K s₁ u₁) (h2 : AreCompatible K s₁ u₂)
    {l₁ l₂ : ℕ} (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂)
    (hv₁ : t + (l₁ : ℝ) • (s₁ - u₁) + s₂ - u₁ ∈ interior K)
    (hv₂ : t + (l₂ : ℝ) • (u₂ - s₂) + u₂ - s₁ ∈ interior K) :
    False := by
  have hnot_u : ¬ AreCompatible K u₁ u₂ := fun h =>
    hTF ⟨s₁, hs₁⟩ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h1 h h2
  obtain ⟨f, hfK, hfU, hfu₁, hfu₂⟩ := exists_normalizedAffine_of_not_areCompatible hK
    (hC hu₁) (hC hu₂) hu hnot_u
  have hft : f t < 1 := (hfU t ht).2
  have hfs₁ : f s₁ ≤ 1 := (hfK s₁ (frontier_mem_body hK (hC hs₁))).2
  have hfs₂ : 0 ≤ f s₂ := (hfK s₂ (frontier_mem_body hK (hC hs₂))).1
  have hl1_ge : (1 : ℝ) ≤ (l₁ : ℝ) := by exact_mod_cast hl₁
  have hl2_ge : (1 : ℝ) ≤ (l₂ : ℝ) := by exact_mod_cast hl₂
  have hfv1 : 0 < f (t + (l₁ : ℝ) • (s₁ - u₁) + s₂ - u₁) := (hfU _ hv₁).1
  rw [affine_map_add_sub, affine_map_add_smul_sub, hfu₁] at hfv1
  have hfv2 : 0 < f (t + (l₂ : ℝ) • (u₂ - s₂) + u₂ - s₁) := (hfU _ hv₂).1
  rw [affine_map_add_sub, affine_map_add_smul_sub, hfu₂] at hfv2
  have ha1 : (l₁ : ℝ) * (f s₁ - 1) ≤ f s₁ - 1 := by nlinarith
  have ha2 : (l₂ : ℝ) * (0 - f s₂) ≤ -f s₂ := by nlinarith
  linarith

private lemma converse_crossing_half {V : Type*} [Fintype V]
    (H : SimpleGraph V) (hTF : IsTriangleFree H)
    {m : ℕ} (hm : 1 ≤ m) (hm3 : m ≤ 3)
    (st en fSt fEn : Fin m → V)
    (hedge : ∀ i, H.Adj (st i) (en i))
    (hflSt_adj : ∀ i, H.Adj (fSt i) (st i))
    (hfl_nonadj : ∀ i, ¬ H.Adj (fSt i) (fEn i))
    (hfl_not_own : ∀ i, fSt i ≠ st i ∧ fEn i ≠ en i)
    (hflSt_inj : Function.Injective fSt)
    (hallSt : ∀ i : Fin m, fSt i ∈ Set.range st)
    (hEnOut : (Finset.univ.filter (fun i : Fin m => fEn i ∉ Set.range en)).card ≤ 1) :
    False := by
  have hex : ∀ i : Fin m, ∃ j : Fin m, st j = fSt i := hallSt
  choose π hπ using hex
  have hπ_inj : Function.Injective π := by
    intro i j hij
    apply hflSt_inj
    rw [← hπ i, ← hπ j, hij]
  have hπ_ne : ∀ i : Fin m, π i ≠ i := by
    intro i hi
    have := hπ i
    rw [hi] at this
    exact (hfl_not_own i).1 this.symm
  have hπ_adj : ∀ i : Fin m, H.Adj (st (π i)) (st i) := by
    intro i; rw [hπ i]; exact hflSt_adj i
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · exact hπ_ne 0 (Subsingleton.elim _ _)
  · have h0 : π 0 = 1 := by
      rcases Fin.exists_iff.mp ⟨π 0, rfl⟩ with _ | _
      all_goals
        have hlt := (π 0).isLt
        have hne := hπ_ne 0
        ext; change (π 0).val = 1
        have hne' : (π 0).val ≠ 0 := fun h => hne (Fin.ext h)
        omega
    have h1 : π 1 = 0 := by
      have hlt := (π 1).isLt
      have hne := hπ_ne 1
      ext; change (π 1).val = 0
      have hne' : (π 1).val ≠ 1 := fun h => hne (Fin.ext h)
      omega
    have hnot0 : fEn 0 ∉ Set.range en := by
      rintro ⟨j, hj⟩
      fin_cases j
      · exact (hfl_not_own 0).2 hj.symm
      · have : H.Adj (fSt 0) (fEn 0) := by
          rw [← hπ 0, h0, ← hj]; exact hedge 1
        exact hfl_nonadj 0 this
    have hnot1 : fEn 1 ∉ Set.range en := by
      rintro ⟨j, hj⟩
      fin_cases j
      · have : H.Adj (fSt 1) (fEn 1) := by
          rw [← hπ 1, h1, ← hj]; exact hedge 0
        exact hfl_nonadj 1 this
      · exact (hfl_not_own 1).2 hj.symm
    have hcard : (Finset.univ.filter (fun i : Fin 2 => fEn i ∉ Set.range en)).card = 2 := by
      have : Finset.univ.filter (fun i : Fin 2 => fEn i ∉ Set.range en) = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        fin_cases i
        · exact hnot0
        · exact hnot1
      rw [this]; simp
    omega
  · -- m = 3: fixed-point-free injection on Fin 3 is a 3-cycle, giving a triangle in H!
    have hne0 : π 0 ≠ 0 := hπ_ne 0
    have hne1 : π (π 0) ≠ π 0 := hπ_ne (π 0)
    have hne2 : π (π 0) ≠ 0 := by
      intro h0
      have hex_k : ∃ k : Fin 3, k ≠ 0 ∧ k ≠ π 0 := by
        have hlt := (π 0).isLt
        have hv : (π 0).val ≠ 0 := fun h => hne0 (Fin.ext h)
        by_cases h1 : (π 0).val = 1
        · exact ⟨2, by decide, fun h => by have := congrArg Fin.val h; omega⟩
        · exact ⟨1, by decide, fun h => by have := congrArg Fin.val h; omega⟩
      rcases hex_k with ⟨k, hk0, hkp⟩
      have hπk_ne0 : π k ≠ 0 := fun h => hkp (hπ_inj (h.trans h0.symm))
      have hπk_nep : π k ≠ π 0 := fun h => hk0 (hπ_inj h)
      have hπk_eq : π k = k := by
        have hv1 : (π k).val ≠ 0 := fun h => hπk_ne0 (Fin.ext h)
        have hv2 : (π k).val ≠ (π 0).val := fun h => hπk_nep (Fin.ext h)
        have hv3 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
        have hv4 : k.val ≠ (π 0).val := fun h => hkp (Fin.ext h)
        have hv5 : (π 0).val ≠ 0 := fun h => hne0 (Fin.ext h)
        ext; omega
      exact hπ_ne k hπk_eq
    have hback : π (π (π 0)) = 0 := by
      have hne_a : π (π (π 0)) ≠ π 0 := fun h => hne2 (hπ_inj h)
      have hne_b : π (π (π 0)) ≠ π (π 0) := hπ_ne (π (π 0))
      have hv1 : (π (π (π 0))).val ≠ (π 0).val := fun h => hne_a (Fin.ext h)
      have hv2 : (π (π (π 0))).val ≠ (π (π 0)).val := fun h => hne_b (Fin.ext h)
      have hv3 : (π 0).val ≠ 0 := fun h => hne0 (Fin.ext h)
      have hv4 : (π (π 0)).val ≠ 0 := fun h => hne2 (Fin.ext h)
      have hv5 : (π (π 0)).val ≠ (π 0).val := fun h => hne1 (Fin.ext h)
      ext; change (π (π (π 0))).val = 0; omega
    have ha1 : H.Adj (st (π 0)) (st 0) := hπ_adj 0
    have ha2 : H.Adj (st (π (π 0))) (st (π 0)) := hπ_adj (π 0)
    have ha3 : H.Adj (st 0) (st (π (π 0))) := by
      have := hπ_adj (π (π 0))
      rwa [hback] at this
    exact hTF (st 0) (st (π 0)) (st (π (π 0))) ha1.symm ha2.symm ha3

/-- **Lemma 5.2(4) (`\label{lem:geom-sides}`):** Converse crossing-upgrade bound:
given `m ≥ 1` distinct edges `e_i = (start_i, end_i)` in a triangle-free graph `H`, each with
two nonadjacent flanks `(fStart_i, fEnd_i)` such that neither flank belongs to its own edge,
distinct edges have distinct start flanks and distinct end flanks, and at most one of the `2m`
flanks lies outside the corresponding endpoint set of the `m` edges, we must have `4 ≤ m`. -/
theorem converse_crossing_upgrade_bound {V : Type*} [Fintype V]
    (H : SimpleGraph V) (hTF : IsTriangleFree H)
    {m : ℕ} (hm : 1 ≤ m)
    (st en fSt fEn : Fin m → V)
    (hedge : ∀ i, H.Adj (st i) (en i))
    (hdisj : ∀ i j, i ≠ j → st i ≠ st j ∧ en i ≠ en j ∧ st i ≠ en j)
    (hflSt_adj : ∀ i, H.Adj (fSt i) (st i))
    (hflEn_adj : ∀ i, H.Adj (fEn i) (en i))
    (hfl_nonadj : ∀ i, ¬ H.Adj (fSt i) (fEn i))
    (hfl_not_own : ∀ i, fSt i ≠ st i ∧ fSt i ≠ en i ∧ fEn i ≠ st i ∧ fEn i ≠ en i)
    (hflSt_inj : Function.Injective fSt)
    (hflEn_inj : Function.Injective fEn)
    (hOutside :
      (Finset.univ.filter (fun i : Fin m => fSt i ∉ Set.range st)).card +
      (Finset.univ.filter (fun i : Fin m => fEn i ∉ Set.range en)).card ≤ 1) :
    4 ≤ m := by
  by_contra hlt
  have hm3 : m ≤ 3 := by omega
  by_cases h0 : (Finset.univ.filter (fun i : Fin m => fSt i ∉ Set.range st)).card = 0
  · have hallSt : ∀ i : Fin m, fSt i ∈ Set.range st := by
      intro i
      by_contra hnot
      have hmem : i ∈ Finset.univ.filter (fun i : Fin m => fSt i ∉ Set.range st) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    exact converse_crossing_half H hTF hm hm3 st en fSt fEn hedge hflSt_adj hfl_nonadj
      (fun i => ⟨(hfl_not_own i).1, (hfl_not_own i).2.2.2⟩) hflSt_inj hallSt (by omega)
  · have h1 : (Finset.univ.filter (fun i : Fin m => fEn i ∉ Set.range en)).card = 0 := by omega
    have hallEn : ∀ i : Fin m, fEn i ∈ Set.range en := by
      intro i
      by_contra hnot
      have hmem : i ∈ Finset.univ.filter (fun i : Fin m => fEn i ∉ Set.range en) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    exact converse_crossing_half H hTF hm hm3 en st fEn fSt
      (fun i => (hedge i).symm) hflEn_adj (fun i h => hfl_nonadj i h.symm)
      (fun i => ⟨(hfl_not_own i).2.2.2, (hfl_not_own i).1⟩) hflEn_inj hallEn (by omega)

/-- Eligibility of a local component `E ⊆ part r \ dist r` on side `r` (tested in the full
ambient family `C`): `E` has odd cardinality and every supported pair `{u, v} ⊆ dist r` has
at least one member with a short partner in `C` lying outside `E`. -/
def IsEligibleLocalComp (K : Set (Fin d → ℝ)) (C : Finset (Fin d → ℝ)) (q : Fin d → ℝ)
    {J : Finset (Fin d → ℝ)} (dist_r : Finset J) (E : Finset (Fin d → ℝ)) : Prop :=
  Odd E.card ∧
  ∀ u ∈ dist_r, ∀ v ∈ dist_r, IsSupportedPair K q u.1 v.1 →
    (∃ w ∈ C, w ∉ E ∧ IsShortPartner K u.1 w) ∨
    (∃ w ∈ C, w ∉ E ∧ IsShortPartner K v.1 w)

/-- **`c`-biased multi-neighbor patch** (used in Section 5.4 Step 2):
near `(1 - ε) i + ε c` for a compatible neighbor `c ∈ C` of `i`, there is a nonempty open
patch `Ω ⊆ interior K` where `i` and all but at most one `H`-neighbor `j` of `i` satisfy
`PatchExclusionsHold K {q} C i j Ω`, and additionally for every `H`-neighbor `j ≠ c` of `i`
and every normalized affine `f` with `f(c) = 1, f(j) = 0`, we have `f(i) < f(t)` on `Ω`. -/
theorem lemma_biased_patch (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqC : q ∉ C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hND : NonDomination K (insert q C) C)
    {i c : Fin d → ℝ} (hi : i ∈ C) (hc : c ∈ C) (hic : AreCompatible K i c) :
    ∃ (Ω : Set (Fin d → ℝ)) (bad : Option (Fin d → ℝ)),
      IsOpen Ω ∧ Ω ⊆ interior K ∧ Ω.Nonempty ∧
      (∀ j ∈ C, AreCompatible K i j → i + j - q ∉ K →
        (∀ b, bad = some b → j ≠ b) →
        PatchExclusionsHold K {q} C i j Ω) ∧
      (∀ t ∈ Ω, ∀ j ∈ C, AreCompatible K i j → j ≠ c →
        ∀ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ, IsNormalizedAffine K f c j → f i < f t) := by
  have hQ : (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K := by
    simpa using hq
  have hDisj : Disjoint ({q} : Finset (Fin d → ℝ)) C := by
    simpa using hqC
  have hND' : NonDomination K (C ∪ {q}) C := by
    have hEq : C ∪ {q} = insert q C := by ext x; simp [or_comm]
    rwa [hEq]
  -- Step 1: Uniform Lipschitz bound `|f x - f y| ≤ (1 / ρ) * ‖x - y‖` for all normalized `f`.
  obtain ⟨x₀, hx₀⟩ := hK.2.2
  obtain ⟨ρ, hρpos, hball_ρ⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hlip : ∀ (f : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (a b : Fin d → ℝ),
      IsNormalizedAffine K f a b → ∀ x y : Fin d → ℝ, |f x - f y| ≤ (2 / ρ) * ‖x - y‖ := by
    intro f a b hf x y
    by_cases hxy : x = y
    · rw [hxy, sub_self, abs_zero, sub_self, norm_zero, mul_zero]
    · have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      let v : Fin d → ℝ := (ρ / (2 * ‖x - y‖)) • (x - y)
      have hv_norm : ‖v‖ < ρ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρpos (mul_pos two_pos hnorm))]
        have : ρ / (2 * ‖x - y‖) * ‖x - y‖ = ρ / 2 := by field_simp
        rw [this]; linarith
      have hx1 : x₀ + v ∈ K := interior_subset (hball_ρ (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv_norm))
      have hx2 : x₀ - v ∈ K := interior_subset (hball_ρ (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv_norm))
      have h1 := hf.1 (x₀ + v) hx1
      have h2 := hf.1 (x₀ - v) hx2
      have hdiff : f (x₀ + v) - f (x₀ - v) = (ρ / ‖x - y‖) * (f x - f y) := by
        have hlin1 : f (x₀ + v) - f x₀ = f.linear v := by
          have hsub : x₀ + v = v +ᵥ x₀ := by simp [vadd_eq_add]; abel
          rw [hsub, f.map_vadd]; simp [vadd_eq_add]
        have hlin2 : f (x₀ - v) - f x₀ = -f.linear v := by
          have hsub : x₀ - v = (-v) +ᵥ x₀ := by simp [vadd_eq_add]; abel
          rw [hsub, f.map_vadd, map_neg]; simp [vadd_eq_add]
        have hfv : f.linear v = (ρ / (2 * ‖x - y‖)) * (f x - f y) := by
          simp only [v, map_smul, smul_eq_mul, affine_linear_sub]
        have : f (x₀ + v) - f (x₀ - v) = 2 * f.linear v := by linarith
        rw [this, hfv]; field_simp
      have habs : |f (x₀ + v) - f (x₀ - v)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [hdiff, abs_mul, abs_of_pos (div_pos hρpos hnorm)] at habs
      have hle : |f x - f y| ≤ ‖x - y‖ / ρ := by
        rw [le_div_iff₀ hρpos]
        have hmul := mul_le_mul_of_nonneg_right habs hnorm.le
        have hsimp : ρ / ‖x - y‖ * |f x - f y| * ‖x - y‖ = ρ * |f x - f y| := by field_simp
        rw [hsimp, one_mul] at hmul
        linarith
      calc |f x - f y| ≤ ‖x - y‖ / ρ := hle
        _ ≤ (2 / ρ) * ‖x - y‖ := by
            have : ‖x - y‖ / ρ = (1 / ρ) * ‖x - y‖ := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (by apply div_le_div_of_nonneg_right; norm_num; linarith) hnorm.le
  -- Step 2: Uniform gap `f i ≤ 1 - γ` over all `j ∈ C` compatible with `i` (`j ≠ c`) and normalized `f`.
  let Scomp : Finset (Fin d → ℝ) := C.filter (fun j => AreCompatible K i j ∧ j ≠ c)
  have hgap_each : ∀ j ∈ Scomp, ∃ η : ℝ, 0 < η ∧
      ∀ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ, IsNormalizedAffine K f c j → f i ≤ 1 - η := by
    intro j hj
    have ⟨hjC, hij, _⟩ := Finset.mem_filter.mp hj
    obtain ⟨z, hz1, hz2⟩ :=
      (areCompatible_iff_inter_interior_nonempty hK (hC hi) (hC hjC) hij.1).mp hij
    rcases Set.mem_add.mp hz1 with ⟨u₁, hu₁, a₁, ha₁, hEq1⟩
    rcases Set.mem_add.mp hz2 with ⟨u₂, hu₂, a₂, ha₂, hEq2⟩
    have ha1_eq : a₁ = i := Set.mem_singleton_iff.mp ha₁
    have ha2_eq : a₂ = j := Set.mem_singleton_iff.mp ha₂
    rw [ha1_eq] at hEq1
    rw [ha2_eq] at hEq2
    have hij_eq : i - j = u₂ - u₁ := by
      have : u₁ + i = u₂ + j := hEq1.trans hEq2.symm
      calc i - j = (u₁ + i) - u₁ - j := by abel
        _ = (u₂ + j) - u₁ - j := by rw [this]
        _ = u₂ - u₁ := by abel
    obtain ⟨r, hrpos, hball_u₂⟩ := Metric.isOpen_iff.mp isOpen_interior u₂ hu₂
    let η : ℝ := r / (2 * (‖u₂ - u₁‖ + 1))
    have hηpos : 0 < η := div_pos hrpos (by positivity)
    have hmem : u₂ + η • (u₂ - u₁) ∈ K := by
      refine interior_subset (hball_u₂ ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hηpos]
      have hlt : ‖u₂ - u₁‖ < ‖u₂ - u₁‖ + 1 := by linarith
      calc η * ‖u₂ - u₁‖ ≤ η * (‖u₂ - u₁‖ + 1) := by nlinarith
        _ = r / 2 := by dsimp [η]; field_simp
        _ < r := by linarith
    refine ⟨η / (1 + η), div_pos hηpos (by linarith), fun f hf => ?_⟩
    have h1 : f (u₂ + η • (u₂ - u₁)) ≤ 1 := (hf.1 _ hmem).2
    have h2 : 0 ≤ f u₁ := (hf.1 _ (interior_subset hu₁)).1
    rw [affine_map_add_smul_sub] at h1
    have hfi : f i = f u₂ - f u₁ := by
      have := affine_linear_sub f i j
      rw [hij_eq, affine_linear_sub, hf.2.2.2, sub_zero] at this
      exact this.symm
    have hprod : (1 + η) * f i ≤ 1 := by nlinarith
    have hdiv : f i ≤ 1 / (1 + η) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + η)]
      nlinarith
    have hsub : 1 / (1 + η) = 1 - η / (1 + η) := by field_simp; ring
    linarith
  choose η_of hη_pos hη_le using hgap_each
  let γ : ℝ := if hne : Scomp.Nonempty then Scomp.inf' hne (fun j => if hj : j ∈ Scomp then η_of j hj else 1) else 1
  have hγ_pos : 0 < γ := by
    by_cases hne : Scomp.Nonempty
    · simp only [γ, dif_pos hne, Finset.lt_inf'_iff]
      intro j hj; simp [dif_pos hj, hη_pos j hj]
    · simp [γ, dif_neg hne]
  have hγ_bound : ∀ j ∈ Scomp, ∀ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ, IsNormalizedAffine K f c j → f i ≤ 1 - γ := by
    intro j hj f hf
    have hne : Scomp.Nonempty := ⟨j, hj⟩
    have hle : γ ≤ η_of j hj := by
      have hinf := Finset.inf'_le (f := fun j => if hj : j ∈ Scomp then η_of j hj else 1) hj
      have hγ_eq : γ = Scomp.inf' hne (fun j => if hj : j ∈ Scomp then η_of j hj else 1) :=
        dif_pos hne
      rw [hγ_eq]
      simpa only [dif_pos hj] using hinf
    linarith [hη_le j hj f hf]
  -- Step 3: Pick `w₀ ∈ interior K` close to `c` so an open ball `U₀ ⊆ interior K` satisfies `f i < f w`.
  have hc_cl : c ∈ closure (interior K) := by
    have h1 : c ∈ closure K := hC hc |>.1
    rwa [← hK.1.closure_interior_eq_closure_of_nonempty_interior hK.2.2] at h1
  let rad : ℝ := ρ * γ / 4
  have hrad_pos : 0 < rad := by positivity
  obtain ⟨w₀, hw₀_int, hw₀_dist⟩ := Metric.mem_closure_iff.mp hc_cl (rad / 2) (by linarith)
  obtain ⟨r₀, hr₀_pos, hball_w₀⟩ := Metric.isOpen_iff.mp isOpen_interior w₀ hw₀_int
  let r₁ : ℝ := min r₀ (rad / 2)
  have hr₁_pos : 0 < r₁ := lt_min hr₀_pos (by linarith)
  let U₀ : Set (Fin d → ℝ) := Metric.ball w₀ r₁
  have hU₀_open : IsOpen U₀ := Metric.isOpen_ball
  have hU₀_sub : U₀ ⊆ interior K :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball_w₀
  have hU₀_ne : U₀.Nonempty := ⟨w₀, Metric.mem_ball_self hr₁_pos⟩
  have hU₀_gap : ∀ w ∈ U₀, ∀ j ∈ Scomp, ∀ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ,
      IsNormalizedAffine K f c j → f i < f w := by
    intro w hw j hj f hf
    have hdw : dist w c < rad := by
      have h1 : dist w w₀ < rad / 2 := lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _)
      have h2 : dist w₀ c < rad / 2 := by rw [dist_comm]; exact hw₀_dist
      linarith [dist_triangle w w₀ c]
    have hdiff : |f w - f c| ≤ (2 / ρ) * ‖w - c‖ := hlip f c j hf w c
    rw [hf.2.2.1] at hdiff
    have hnorm_lt : ‖w - c‖ < rad := by rwa [← dist_eq_norm]
    have hlt_half : (2 / ρ) * ‖w - c‖ < γ / 2 := by
      calc (2 / ρ) * ‖w - c‖ < (2 / ρ) * rad := mul_lt_mul_of_pos_left hnorm_lt (by positivity)
        _ = γ / 2 := by dsimp [rad]; field_simp; ring
    have hfw : 1 - γ / 2 < f w := by linarith [(abs_le.mp hdiff).1]
    linarith [hγ_bound j hj f hf]
  -- Step 4: Narrow `U₀` into at most one illuminating cone `S_b` of an `H`-neighbor `b` of `i`.
  let NH : Finset (Fin d → ℝ) := C.filter (fun j => AreCompatible K i j ∧ i + j - q ∉ K)
  let cone : (Fin d → ℝ) → Set (Fin d → ℝ) := fun j => {w | Illuminates K (w - i) j}
  have hcone_open : ∀ j, IsOpen (cone j) := by
    intro j
    rw [isOpen_iff_forall_mem_open]
    rintro w ⟨hwi, s, hspos, hmem⟩
    have hcont : Continuous (fun w' : Fin d → ℝ => j + s • (w' - i)) := by fun_prop
    let V := {w' : Fin d → ℝ | w' ≠ i} ∩ (fun w' => j + s • (w' - i)) ⁻¹' interior K
    refine ⟨V, ?_, ?_, ?_⟩
    · rintro w' ⟨hw'ne, hw'mem⟩
      exact ⟨sub_ne_zero.mpr hw'ne, s, hspos, hw'mem⟩
    · exact isOpen_ne.inter (isOpen_interior.preimage hcont)
    · exact ⟨sub_ne_zero.mp hwi, hmem⟩
  have hcone_disj : ∀ j₁ ∈ NH, ∀ j₂ ∈ NH, j₁ ≠ j₂ →
      ∀ w ∈ interior K, w ∈ cone j₁ → w ∉ cone j₂ := by
    intro j₁ hj₁ j₂ hj₂ hne w hw hc₁ hc₂
    have hj1C := (Finset.mem_filter.mp hj₁).1
    have hj2C := (Finset.mem_filter.mp hj₂).1
    have hij1 := (Finset.mem_filter.mp hj₁).2.1
    have hij2 := (Finset.mem_filter.mp hj₂).2.1
    have hwi : w - i ≠ 0 := hc₁.1
    have hli : Illuminates K (w - i) i := ⟨hwi, 1, one_pos, by simpa using hw⟩
    have hadj12 : (compatGraph K C).Adj ⟨j₁, hj1C⟩ ⟨j₂, hj2C⟩ := ⟨hne, w - i, hc₁, hc₂⟩
    exact hTF ⟨i, hi⟩ ⟨j₁, hj1C⟩ ⟨j₂, hj2C⟩ hij1 hadj12 hij2
  have hchoose_U : ∃ (U₁ : Set (Fin d → ℝ)) (bad : Option (Fin d → ℝ)),
      IsOpen U₁ ∧ U₁ ⊆ U₀ ∧ U₁.Nonempty ∧
      ∀ j ∈ NH, (∀ b, bad = some b → j ≠ b) → ∀ w ∈ U₁, w ∉ cone j := by
    by_cases hex : ∃ b ∈ NH, (U₀ ∩ cone b).Nonempty
    · rcases hex with ⟨b, hbNH, hne⟩
      refine ⟨U₀ ∩ cone b, some b, hU₀_open.inter (hcone_open b), Set.inter_subset_left, hne, ?_⟩
      intro j hjNH hjb w hw
      exact hcone_disj b hbNH j hjNH (hjb b rfl).symm w (hU₀_sub hw.1) hw.2
    · push Not at hex
      refine ⟨U₀, none, hU₀_open, Set.Subset.rfl, hU₀_ne, ?_⟩
      intro j hjNH _ w hw hwc
      exact (Set.not_nonempty_iff_eq_empty.mpr (hex j hjNH)) ⟨w, hw, hwc⟩
  rcases hchoose_U with ⟨U₁, bad, hU₁_open, hU₁_sub, hU₁_ne, hU₁_avoid⟩
  -- Step 5: Find small `δ > 0` such that every `t ∈ interior K` with `‖t - i‖ < δ` satisfies
  -- ALL conditions of `PatchExclusionsHold K {q} C i j` EXCEPT `t + j - i ∉ interior K` (which
  -- `U₁` already enforces automatically on `(1 - ε) • i + ε • U₁`!).
  -- Let's prove the finite uniform proximity threshold `δ > 0` using `lemma_supporting_slack`
  -- and `exists_normalizedAffine_of_not_areCompatible`!
  -- First, `K` is closed (`hK.2.1.isClosed`), and `C ∪ {q}` is finite.
  have hKclosed : IsClosed K := hK.2.1.isClosed
  -- (A) `2 • i - a ∉ K` for all `a ∈ (C ∪ {q}).erase i` (by `lemma_supporting_slack`).
  have h2i_notK : ∀ a ∈ (C ∪ {q}).erase i, (2 : ℝ) • i - a ∉ K := by
    intro a ha
    have ⟨hai, haU⟩ := Finset.mem_erase.mp ha
    exact (lemma_supporting_slack hd hK hQ hC hDisj hND' hi haU hai).2
  -- (B) `i + j - a ∉ K` for `j ∈ NH`, `a ∈ (C ∪ {q}).erase j`, `a ≠ i`:
  have hij_notK : ∀ j ∈ NH, ∀ a ∈ (C ∪ {q}).erase j, a ≠ i → i + j - a ∉ K := by
    intro j hj a ha hai
    have ⟨haj, haU⟩ := Finset.mem_erase.mp ha
    have ⟨hjC, hij, hqnot⟩ := Finset.mem_filter.mp hj
    rcases Finset.mem_union.mp haU with haC | haq
    · intro hmem
      have hbl := lemma_midpoint_blocker hd hK (hC hi) (hC hjC) (hC haC) hai haj hij hmem
      exact hTF ⟨i, hi⟩ ⟨j, hjC⟩ ⟨a, haC⟩ hij
        ⟨haj.symm, let ⟨u, hu1, hu2⟩ := hbl.2.2; ⟨u, hu2, hu1⟩⟩
        ⟨hai.symm, let ⟨u, hu1, hu2⟩ := hbl.1.2; ⟨u, hu2, hu1⟩⟩
    · have ha_eq : a = q := Finset.mem_singleton.mp haq
      subst ha_eq; exact hqnot
  -- (C) For `(2b-i)`: for each `a, c ∈ C` with `a ≠ i, c ≠ i, c ≠ a`, supporting slack `g_a` at `a`
  -- positive at `c` gives `g_a(t + l(a - i) + a - c) ≤ g_a(t) - g_a(i) - g_a(c) < 0` for `t` near `i`!
  have h2bi : ∀ a ∈ C, ∀ c ∈ C, a ≠ i → c ≠ i → c ≠ a →
      ∃ δ > 0, ∀ t : Fin d → ℝ, ‖t - i‖ < δ →
        ∀ l : ℕ, 1 ≤ l → t + (l : ℝ) • (a - i) + a - c ∉ interior K := by
    intro a ha c hc hai hci hca
    obtain ⟨ga, hga_nn, hga_a, hga_c⟩ :=
      (lemma_supporting_slack hd hK hQ hC hDisj hND' ha (Finset.mem_union_left _ hc) hca).1
    have hcont : Continuous ga := AffineMap.continuous_of_finiteDimensional ga
    have hopen : IsOpen {t : Fin d → ℝ | ga t < ga i + ga c} :=
      isOpen_lt hcont continuous_const
    have hmem_i : i ∈ {t : Fin d → ℝ | ga t < ga i + ga c} := by simp [hga_c]
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hopen i hmem_i
    refine ⟨δ, hδpos, fun t ht l hl hmem => ?_⟩
    have hlt : ga t < ga i + ga c := hball (by rwa [Metric.mem_ball, dist_eq_norm])
    have hnn : 0 ≤ ga (t + (l : ℝ) • (a - i) + a - c) := hga_nn _ (interior_subset hmem)
    rw [affine_map_add_sub, affine_map_add_smul_sub, hga_a] at hnn
    have hgi_nn : 0 ≤ ga i := hga_nn i (frontier_mem_body hK (hC hi))
    have hl_ge : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    nlinarith
  -- (D) For `(2b-ii)`: for `a, c ∈ C` compatible with `i` / `a` and `c ≠ i`: `i + a - c ∉ K`!
  have h2bii : ∀ a ∈ C, ∀ c ∈ C, AreCompatible K i a → AreCompatible K c a → c ≠ i →
      i + a - c ∉ K := by
    intro a ha c hc hia hca hci hmem
    have hbl := lemma_midpoint_blocker hd hK (hC hi) (hC ha) (hC hc) hci hca.1 hia hmem
    exact hTF ⟨i, hi⟩ ⟨a, ha⟩ ⟨c, hc⟩ hia
      ⟨hca.1.symm, let ⟨u, hu1, hu2⟩ := hca.2; ⟨u, hu2, hu1⟩⟩
      ⟨hci.symm, let ⟨u, hu1, hu2⟩ := hbl.1.2; ⟨u, hu2, hu1⟩⟩
  -- (E) For `(2b-iii)`: for `d0, e0, c0, a0 ∈ C` with `d0 ≠ c0`, `d0 ~ e0`, `e0 ~ c0`:
  have h2biii : ∀ d0 ∈ C, ∀ e0 ∈ C, ∀ c0 ∈ C, ∀ a0 ∈ C,
      d0 ≠ c0 → AreCompatible K d0 e0 → AreCompatible K e0 c0 →
      ∃ δ > 0, ∀ t : Fin d → ℝ, ‖t - i‖ < δ → ∀ l : ℕ, 1 ≤ l →
        let s := t + (l : ℝ) • (c0 - a0)
        ¬ (s + e0 - d0 ∈ interior K ∧ s + c0 - e0 ∈ interior K ∧ s + i - a0 ∈ interior K) := by
    intro d0 hd0 e0 he0 c0 hc0 a0 ha0 hdc hde hec
    have hnot : ¬ AreCompatible K d0 c0 := fun h =>
      hTF ⟨d0, hd0⟩ ⟨e0, he0⟩ ⟨c0, hc0⟩ hde hec h
    obtain ⟨f, hfK, hfU, hfd, hfc⟩ := exists_normalizedAffine_of_not_areCompatible hK
      (hC hd0) (hC hc0) hdc hnot
    by_cases hlt_half : f i - f a0 < 1 / 2
    · have hcont : Continuous f := AffineMap.continuous_of_finiteDimensional f
      have hopen : IsOpen {t : Fin d → ℝ | f t - f a0 < 1 / 2} :=
        isOpen_lt (hcont.sub continuous_const) continuous_const
      obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hopen i hlt_half
      refine ⟨δ, hδpos, fun t ht l hl ⟨h1, h2, _⟩ => ?_⟩
      have hft : f t - f a0 < 1 / 2 := hball (by rwa [Metric.mem_ball, dist_eq_norm])
      have hf1 : 0 < f (t + (l : ℝ) • (c0 - a0) + e0 - d0) := (hfU _ h1).1
      have hf2 : 0 < f (t + (l : ℝ) • (c0 - a0) + c0 - e0) := (hfU _ h2).1
      rw [affine_map_add_sub, affine_map_add_smul_sub, hfd, hfc] at hf1
      rw [affine_map_add_sub, affine_map_add_smul_sub, hfc] at hf2
      have hfa_nn : 0 ≤ f a0 := (hfK a0 (frontier_mem_body hK (hC ha0))).1
      have hl_ge : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      nlinarith
    · refine ⟨1, one_pos, fun t _ l _ ⟨h1, h2, h3⟩ => ?_⟩
      have hf1 : 0 < f (t + (l : ℝ) • (c0 - a0) + e0 - d0) := (hfU _ h1).1
      have hf2 : 0 < f (t + (l : ℝ) • (c0 - a0) + c0 - e0) := (hfU _ h2).1
      have hf3 : f (t + (l : ℝ) • (c0 - a0) + i - a0) < 1 := (hfU _ h3).2
      rw [affine_map_add_sub, affine_map_add_smul_sub, hfd, hfc] at hf1
      rw [affine_map_add_sub, affine_map_add_smul_sub, hfc] at hf2
      rw [affine_map_add_sub, affine_map_add_smul_sub, hfc] at hf3
      linarith
  -- (F) For `(2b-iv)`: for `j ∈ NH`, `a ∈ C` compatible with `j`, `a ≠ i`:
  have h2biv : ∀ j ∈ NH, ∀ a ∈ C, AreCompatible K j a → a ≠ i →
      ∃ δ > 0, ∃ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ, IsNormalizedAffine K f a i ∧
        ∀ t : Fin d → ℝ, ‖t - i‖ < δ → f t + f j < 1 := by
    intro j hj a ha hja hai
    have ⟨hjC, hij, _⟩ := Finset.mem_filter.mp hj
    have hnot : ¬ AreCompatible K a i := fun h =>
      hTF ⟨j, hjC⟩ ⟨a, ha⟩ ⟨i, hi⟩ hja h ⟨hij.1.symm, let ⟨u, hu1, hu2⟩ := hij.2; ⟨u, hu2, hu1⟩⟩
    obtain ⟨f, hf⟩ := exists_normalizedAffine_of_not_areCompatible hK (hC ha) (hC hi) hai hnot
    -- Show `f j < 1` since `AreCompatible K i j` and `f i = 0`:
    have hfj_lt : f j < 1 := by
      obtain ⟨z, hz1, hz2⟩ :=
        (areCompatible_iff_inter_interior_nonempty hK (hC hi) (hC hjC) hij.1).mp hij
      rcases Set.mem_add.mp hz1 with ⟨u₁, hu₁, a₁, ha₁, hEq1⟩
      rcases Set.mem_add.mp hz2 with ⟨u₂, hu₂, a₂, ha₂, hEq2⟩
      have ha1_eq : a₁ = i := Set.mem_singleton_iff.mp ha₁
      have ha2_eq : a₂ = j := Set.mem_singleton_iff.mp ha₂
      rw [ha1_eq] at hEq1
      rw [ha2_eq] at hEq2
      have hsub : j = u₁ + i - u₂ := by
        have : u₁ + i = u₂ + j := hEq1.trans hEq2.symm
        calc j = (u₂ + j) - u₂ := by abel
          _ = u₁ + i - u₂ := by rw [← this]
      have hfj_eq := congrArg f hsub
      rw [affine_map_add_sub, hf.2.2.2] at hfj_eq
      linarith [(hf.2.1 u₁ hu₁).2, (hf.2.1 u₂ hu₂).1]
    have hcont : Continuous f := AffineMap.continuous_of_finiteDimensional f
    have hopen : IsOpen {t : Fin d → ℝ | f t + f j < 1} :=
      isOpen_lt (hcont.add continuous_const) continuous_const
    have hmem_i : i ∈ {t : Fin d → ℝ | f t + f j < 1} := by simp [hf.2.2.2, hfj_lt]
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hopen i hmem_i
    exact ⟨δ, hδpos, f, hf, fun t ht => hball (by rwa [Metric.mem_ball, dist_eq_norm])⟩
  -- (G) For `(2b-v)`: for `j ∈ NH`, `d0, e0, a0 ∈ C` with `d0 ≠ a0`, `d0 ~ e0`, `e0 ~ a0`:
  have h2bv : ∀ j ∈ NH, ∀ d0 ∈ C, ∀ e0 ∈ C, ∀ a0 ∈ C,
      d0 ≠ a0 → AreCompatible K d0 e0 → AreCompatible K e0 a0 →
      ∃ δ > 0, ∀ t : Fin d → ℝ, ‖t - i‖ < δ → ∀ l : ℕ, 1 ≤ l →
        let s := t + (l : ℝ) • (a0 - j)
        ¬ (s + e0 - d0 ∈ interior K ∧ s + a0 - e0 ∈ interior K ∧ s + i - j ∈ interior K) := by
    intro j hj d0 hd0 e0 he0 a0 ha0 hda hde hea
    have hnot : ¬ AreCompatible K d0 a0 := fun h =>
      hTF ⟨d0, hd0⟩ ⟨e0, he0⟩ ⟨a0, ha0⟩ hde hea h
    obtain ⟨f, hfK, hfU, hfd, hfa⟩ := exists_normalizedAffine_of_not_areCompatible hK
      (hC hd0) (hC ha0) hda hnot
    have hjC := (Finset.mem_filter.mp hj).1
    by_cases hlt_half : f i - f j < 1 / 2
    · have hcont : Continuous f := AffineMap.continuous_of_finiteDimensional f
      have hopen : IsOpen {t : Fin d → ℝ | f t - f j < 1 / 2} :=
        isOpen_lt (hcont.sub continuous_const) continuous_const
      obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hopen i hlt_half
      refine ⟨δ, hδpos, fun t ht l hl ⟨h1, h2, _⟩ => ?_⟩
      have hft : f t - f j < 1 / 2 := hball (by rwa [Metric.mem_ball, dist_eq_norm])
      have hf1 : 0 < f (t + (l : ℝ) • (a0 - j) + e0 - d0) := (hfU _ h1).1
      have hf2 : 0 < f (t + (l : ℝ) • (a0 - j) + a0 - e0) := (hfU _ h2).1
      rw [affine_map_add_sub, affine_map_add_smul_sub, hfd, hfa] at hf1
      rw [affine_map_add_sub, affine_map_add_smul_sub, hfa] at hf2
      have hfj_nn : 0 ≤ f j := (hfK j (frontier_mem_body hK (hC hjC))).1
      have hl_ge : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      nlinarith
    · refine ⟨1, one_pos, fun t _ l _ ⟨h1, h2, h3⟩ => ?_⟩
      have hf1 : 0 < f (t + (l : ℝ) • (a0 - j) + e0 - d0) := (hfU _ h1).1
      have hf2 : 0 < f (t + (l : ℝ) • (a0 - j) + a0 - e0) := (hfU _ h2).1
      have hf3 : f (t + (l : ℝ) • (a0 - j) + i - j) < 1 := (hfU _ h3).2
      rw [affine_map_add_sub, affine_map_add_smul_sub, hfd, hfa] at hf1
      rw [affine_map_add_sub, affine_map_add_smul_sub, hfa] at hf2
      rw [affine_map_add_sub, affine_map_add_smul_sub, hfa] at hf3
      linarith
  -- Collect a single `δ > 0` for all finitely many open-neighborhood conditions near `i`!
  have hfin_open : ∃ δ > 0, ∀ t : Fin d → ℝ, ‖t - i‖ < δ →
      (∀ a ∈ (C ∪ {q}).erase i, t + i - a ∉ K) ∧
      (∀ j ∈ NH, ∀ a ∈ (C ∪ {q}).erase j, a ≠ i → t + j - a ∉ K) ∧
      (∀ a ∈ C, ∀ c ∈ C, a ≠ i → c ≠ i → c ≠ a → ∀ l : ℕ, 1 ≤ l →
        t + (l : ℝ) • (a - i) + a - c ∉ interior K) ∧
      (∀ a ∈ C, ∀ c ∈ C, AreCompatible K i a → AreCompatible K c a → c ≠ i →
        t + a - c ∉ interior K) ∧
      (∀ d0 ∈ C, ∀ e0 ∈ C, ∀ c0 ∈ C, ∀ a0 ∈ C,
        d0 ≠ c0 → AreCompatible K d0 e0 → AreCompatible K e0 c0 →
        ∀ l : ℕ, 1 ≤ l →
          let s := t + (l : ℝ) • (c0 - a0)
          ¬ (s + e0 - d0 ∈ interior K ∧ s + c0 - e0 ∈ interior K ∧ s + i - a0 ∈ interior K)) ∧
      (∀ j ∈ NH, ∀ a ∈ C, AreCompatible K j a → a ≠ i →
        ∃ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ, IsNormalizedAffine K f a i ∧ f t + f j < 1) ∧
      (∀ j ∈ NH, ∀ d0 ∈ C, ∀ e0 ∈ C, ∀ a0 ∈ C,
        d0 ≠ a0 → AreCompatible K d0 e0 → AreCompatible K e0 a0 →
        ∀ l : ℕ, 1 ≤ l →
          let s := t + (l : ℝ) • (a0 - j)
          ¬ (s + e0 - d0 ∈ interior K ∧ s + a0 - e0 ∈ interior K ∧ s + i - j ∈ interior K)) := by
    -- Each of the 7 conditions holds on an open neighborhood of `i` (finite intersection of opens!).
    have h1 : ∃ W : Set (Fin d → ℝ), IsOpen W ∧ i ∈ W ∧
        ∀ t ∈ W, ∀ a ∈ (C ∪ {q}).erase i, t + i - a ∉ K := by
      let W := ⋂ a ∈ (C ∪ {q}).erase i, (fun t : Fin d → ℝ => t + i - a) ⁻¹' Kᶜ
      refine ⟨W, isOpen_biInter_finset (fun a _ => hKclosed.isOpen_compl.preimage
        ((continuous_id.add continuous_const).sub continuous_const)), ?_, ?_⟩
      · simp only [W, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
        intro a ha; convert h2i_notK a ha using 1; rw [two_smul]
      · intro t ht a ha; exact (Set.mem_iInter₂.mp ht a ha)
    have h2 : ∃ W : Set (Fin d → ℝ), IsOpen W ∧ i ∈ W ∧
        ∀ t ∈ W, ∀ j ∈ NH, ∀ a ∈ (C ∪ {q}).erase j, a ≠ i → t + j - a ∉ K := by
      let W := ⋂ j ∈ NH, ⋂ a ∈ ((C ∪ {q}).erase j).filter (· ≠ i),
        (fun t : Fin d → ℝ => t + j - a) ⁻¹' Kᶜ
      refine ⟨W, isOpen_biInter_finset (fun j _ => isOpen_biInter_finset (fun a _ =>
        hKclosed.isOpen_compl.preimage ((continuous_id.add continuous_const).sub continuous_const))),
        ?_, ?_⟩
      · simp only [W, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff, Finset.mem_filter]
        intro j hj a ⟨ha, hai⟩; exact hij_notK j hj a ha hai
      · intro t ht j hj a ha hai
        exact Set.mem_iInter₂.mp (Set.mem_iInter₂.mp ht j hj) a (Finset.mem_filter.mpr ⟨ha, hai⟩)
    have h3 : ∃ W : Set (Fin d → ℝ), IsOpen W ∧ i ∈ W ∧
        ∀ t ∈ W, ∀ a ∈ C, ∀ c ∈ C, a ≠ i → c ≠ i → c ≠ a → ∀ l : ℕ, 1 ≤ l →
          t + (l : ℝ) • (a - i) + a - c ∉ interior K := by
      let P := (C ×ˢ C).filter (fun p => p.1 ≠ i ∧ p.2 ≠ i ∧ p.2 ≠ p.1)
      have hball_p : ∀ p ∈ P, ∃ δ > 0, ∀ t : Fin d → ℝ, ‖t - i‖ < δ →
          ∀ l : ℕ, 1 ≤ l → t + (l : ℝ) • (p.1 - i) + p.1 - p.2 ∉ interior K := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, h1, h2, h3⟩
        rcases Finset.mem_product.mp hmem with ⟨ha, hc⟩
        exact h2bi p.1 ha p.2 hc h1 h2 h3
      choose δp hδp_pos hδp using hball_p
      let W := ⋂ p ∈ P, Metric.ball i (if hp : p ∈ P then δp p hp else 1)
      refine ⟨W, isOpen_biInter_finset (fun _ _ => Metric.isOpen_ball), ?_, ?_⟩
      · simp only [W, Set.mem_iInter, Metric.mem_ball, dist_self]
        intro p hp; simp [dif_pos hp, hδp_pos p hp]
      · intro t ht a ha c hc hai hci hca l hl
        have hp : (a, c) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hc⟩, hai, hci, hca⟩
        have hmt := Set.mem_iInter₂.mp ht (a, c) hp
        simp only [dif_pos hp, Metric.mem_ball, dist_eq_norm] at hmt
        exact hδp (a, c) hp t hmt l hl
    have h4 : ∃ W : Set (Fin d → ℝ), IsOpen W ∧ i ∈ W ∧
        ∀ t ∈ W, ∀ a ∈ C, ∀ c ∈ C, AreCompatible K i a → AreCompatible K c a → c ≠ i →
          t + a - c ∉ interior K := by
      let P := (C ×ˢ C).filter (fun p => AreCompatible K i p.1 ∧ AreCompatible K p.2 p.1 ∧ p.2 ≠ i)
      let W := ⋂ p ∈ P, (fun t : Fin d → ℝ => t + p.1 - p.2) ⁻¹' Kᶜ
      refine ⟨W, isOpen_biInter_finset (fun _ _ => hKclosed.isOpen_compl.preimage
        ((continuous_id.add continuous_const).sub continuous_const)), ?_, ?_⟩
      · simp only [W, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, hia, hca, hci⟩
        rcases Finset.mem_product.mp hmem with ⟨ha, hc⟩
        exact h2bii p.1 ha p.2 hc hia hca hci
      · intro t ht a ha c hc hia hca hci hmem
        have hp : (a, c) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hc⟩, hia, hca, hci⟩
        exact Set.mem_iInter₂.mp ht (a, c) hp (interior_subset hmem)
    have h5 : ∃ W : Set (Fin d → ℝ), IsOpen W ∧ i ∈ W ∧
        ∀ t ∈ W, ∀ d0 ∈ C, ∀ e0 ∈ C, ∀ c0 ∈ C, ∀ a0 ∈ C,
          d0 ≠ c0 → AreCompatible K d0 e0 → AreCompatible K e0 c0 →
          ∀ l : ℕ, 1 ≤ l →
            let s := t + (l : ℝ) • (c0 - a0)
            ¬ (s + e0 - d0 ∈ interior K ∧ s + c0 - e0 ∈ interior K ∧ s + i - a0 ∈ interior K) := by
      let P := ((C ×ˢ C) ×ˢ (C ×ˢ C)).filter (fun p =>
        p.1.1 ≠ p.2.1 ∧ AreCompatible K p.1.1 p.1.2 ∧ AreCompatible K p.1.2 p.2.1)
      have hball_p : ∀ p ∈ P, ∃ δ > 0, ∀ t : Fin d → ℝ, ‖t - i‖ < δ → ∀ l : ℕ, 1 ≤ l →
          let s := t + (l : ℝ) • (p.2.1 - p.2.2)
          ¬ (s + p.1.2 - p.1.1 ∈ interior K ∧ s + p.2.1 - p.1.2 ∈ interior K ∧ s + i - p.2.2 ∈ interior K) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, h1, h2, h3⟩
        rcases Finset.mem_product.mp hmem with ⟨h12, h34⟩
        rcases Finset.mem_product.mp h12 with ⟨hd0, he0⟩
        rcases Finset.mem_product.mp h34 with ⟨hc0, ha0⟩
        exact h2biii p.1.1 hd0 p.1.2 he0 p.2.1 hc0 p.2.2 ha0 h1 h2 h3
      choose δp hδp_pos hδp using hball_p
      let W := ⋂ p ∈ P, Metric.ball i (if hp : p ∈ P then δp p hp else 1)
      refine ⟨W, isOpen_biInter_finset (fun _ _ => Metric.isOpen_ball), ?_, ?_⟩
      · simp only [W, Set.mem_iInter, Metric.mem_ball, dist_self]
        intro p hp; simp [dif_pos hp, hδp_pos p hp]
      · intro t ht d0 hd0 e0 he0 c0 hc0 a0 ha0 hdc hde hec l hl
        have hp : ((d0, e0), (c0, a0)) ∈ P := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hd0, he0⟩, Finset.mem_product.mpr ⟨hc0, ha0⟩⟩,
           hdc, hde, hec⟩
        have hmt := Set.mem_iInter₂.mp ht ((d0, e0), (c0, a0)) hp
        simp only [dif_pos hp, Metric.mem_ball, dist_eq_norm] at hmt
        exact hδp ((d0, e0), (c0, a0)) hp t hmt l hl
    have h6 : ∃ W : Set (Fin d → ℝ), IsOpen W ∧ i ∈ W ∧
        ∀ t ∈ W, ∀ j ∈ NH, ∀ a ∈ C, AreCompatible K j a → a ≠ i →
          ∃ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ, IsNormalizedAffine K f a i ∧ f t + f j < 1 := by
      let P := (NH ×ˢ C).filter (fun p => AreCompatible K p.1 p.2 ∧ p.2 ≠ i)
      have hball_p : ∀ p ∈ P, ∃ δ > 0, ∃ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ, IsNormalizedAffine K f p.2 i ∧
          ∀ t : Fin d → ℝ, ‖t - i‖ < δ → f t + f p.1 < 1 := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, hja, hai⟩
        rcases Finset.mem_product.mp hmem with ⟨hj, ha⟩
        exact h2biv p.1 hj p.2 ha hja hai
      choose δp hδp_pos fp hfp_norm hfp using hball_p
      let W := ⋂ p ∈ P, Metric.ball i (if hp : p ∈ P then δp p hp else 1)
      refine ⟨W, isOpen_biInter_finset (fun _ _ => Metric.isOpen_ball), ?_, ?_⟩
      · simp only [W, Set.mem_iInter, Metric.mem_ball, dist_self]
        intro p hp; simp [dif_pos hp, hδp_pos p hp]
      · intro t ht j hj a ha hja hai
        have hp : (j, a) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, ha⟩, hja, hai⟩
        have hmt := Set.mem_iInter₂.mp ht (j, a) hp
        simp only [dif_pos hp, Metric.mem_ball, dist_eq_norm] at hmt
        exact ⟨fp (j, a) hp, hfp_norm (j, a) hp, hfp (j, a) hp t hmt⟩
    have h7 : ∃ W : Set (Fin d → ℝ), IsOpen W ∧ i ∈ W ∧
        ∀ t ∈ W, ∀ j ∈ NH, ∀ d0 ∈ C, ∀ e0 ∈ C, ∀ a0 ∈ C,
          d0 ≠ a0 → AreCompatible K d0 e0 → AreCompatible K e0 a0 →
          ∀ l : ℕ, 1 ≤ l →
            let s := t + (l : ℝ) • (a0 - j)
            ¬ (s + e0 - d0 ∈ interior K ∧ s + a0 - e0 ∈ interior K ∧ s + i - j ∈ interior K) := by
      let P := ((NH ×ˢ C) ×ˢ (C ×ˢ C)).filter (fun p =>
        p.1.2 ≠ p.2.2 ∧ AreCompatible K p.1.2 p.2.1 ∧ AreCompatible K p.2.1 p.2.2)
      have hball_p : ∀ p ∈ P, ∃ δ > 0, ∀ t : Fin d → ℝ, ‖t - i‖ < δ → ∀ l : ℕ, 1 ≤ l →
          let s := t + (l : ℝ) • (p.2.2 - p.1.1)
          ¬ (s + p.2.1 - p.1.2 ∈ interior K ∧ s + p.2.2 - p.2.1 ∈ interior K ∧ s + i - p.1.1 ∈ interior K) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, h1, h2, h3⟩
        rcases Finset.mem_product.mp hmem with ⟨h12, h34⟩
        rcases Finset.mem_product.mp h12 with ⟨hj, hd0⟩
        rcases Finset.mem_product.mp h34 with ⟨he0, ha0⟩
        exact h2bv p.1.1 hj p.1.2 hd0 p.2.1 he0 p.2.2 ha0 h1 h2 h3
      choose δp hδp_pos hδp using hball_p
      let W := ⋂ p ∈ P, Metric.ball i (if hp : p ∈ P then δp p hp else 1)
      refine ⟨W, isOpen_biInter_finset (fun _ _ => Metric.isOpen_ball), ?_, ?_⟩
      · simp only [W, Set.mem_iInter, Metric.mem_ball, dist_self]
        intro p hp; simp [dif_pos hp, hδp_pos p hp]
      · intro t ht j hj d0 hd0 e0 he0 a0 ha0 hda hde hea l hl
        have hp : ((j, d0), (e0, a0)) ∈ P := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hj, hd0⟩, Finset.mem_product.mpr ⟨he0, ha0⟩⟩,
           hda, hde, hea⟩
        have hmt := Set.mem_iInter₂.mp ht ((j, d0), (e0, a0)) hp
        simp only [dif_pos hp, Metric.mem_ball, dist_eq_norm] at hmt
        exact hδp ((j, d0), (e0, a0)) hp t hmt l hl
    rcases h1 with ⟨W1, ho1, hi1, hw1⟩
    rcases h2 with ⟨W2, ho2, hi2, hw2⟩
    rcases h3 with ⟨W3, ho3, hi3, hw3⟩
    rcases h4 with ⟨W4, ho4, hi4, hw4⟩
    rcases h5 with ⟨W5, ho5, hi5, hw5⟩
    rcases h6 with ⟨W6, ho6, hi6, hw6⟩
    rcases h7 with ⟨W7, ho7, hi7, hw7⟩
    let W := W1 ∩ W2 ∩ W3 ∩ W4 ∩ W5 ∩ W6 ∩ W7
    have hoW : IsOpen W := (((((ho1.inter ho2).inter ho3).inter ho4).inter ho5).inter ho6).inter ho7
    have hiW : i ∈ W := ⟨⟨⟨⟨⟨⟨hi1, hi2⟩, hi3⟩, hi4⟩, hi5⟩, hi6⟩, hi7⟩
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hoW i hiW
    refine ⟨δ, hδpos, fun t ht => ?_⟩
    have hmt : t ∈ W := hball (by rwa [Metric.mem_ball, dist_eq_norm])
    exact ⟨hw1 t hmt.1.1.1.1.1.1, hw2 t hmt.1.1.1.1.1.2, hw3 t hmt.1.1.1.1.2,
      hw4 t hmt.1.1.1.2, hw5 t hmt.1.1.2, hw6 t hmt.1.2, hw7 t hmt.2⟩
  rcases hfin_open with ⟨δ, hδpos, hδ⟩
  -- Step 6: Shrink `U₁` to a bounded open ball `B(w₁, r₂) ⊆ U₁`, then scale by small `ε ∈ (0, 1)`!
  obtain ⟨w₁, hw₁⟩ := hU₁_ne
  obtain ⟨r₂, hr₂_pos, hball_w₁⟩ := Metric.isOpen_iff.mp hU₁_open w₁ hw₁
  let M : ℝ := ‖w₁ - i‖ + r₂ + 1
  have hMpos : 0 < M := by positivity
  let ε : ℝ := min (1 / 2) (δ / (2 * M))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let φ : (Fin d → ℝ) → (Fin d → ℝ) := fun w => (1 - ε) • i + ε • w
  let Ω : Set (Fin d → ℝ) := φ '' Metric.ball w₁ r₂
  have hΩ_open : IsOpen Ω := by
    have hhom : IsOpenMap φ := by
      have h1 : IsOpenMap (fun w : Fin d → ℝ => ε • w) := isOpenMap_smul₀ hε_pos.ne'
      have h2 : IsOpenMap (fun w : Fin d → ℝ => (1 - ε) • i + w) :=
        (Homeomorph.addLeft ((1 - ε) • i)).isOpenMap
      exact h2.comp h1
    exact hhom _ Metric.isOpen_ball
  have hΩ_ne : Ω.Nonempty := ⟨φ w₁, w₁, Metric.mem_ball_self hr₂_pos, rfl⟩
  have hΩ_sub : Ω ⊆ interior K := by
    rintro _ ⟨w, hw, rfl⟩
    have hw_int : w ∈ interior K := hU₀_sub (hU₁_sub (hball_w₁ hw))
    have hi_K : i ∈ K := frontier_mem_body hK (hC hi)
    -- Convex combination of `i ∈ K` and `w ∈ interior K` with positive weight `ε` lies in `interior K`.
    have hconv : (1 - ε) • i + ε • w ∈ interior K := by
      have hsub : (fun x : Fin d → ℝ => (1 - ε) • i + ε • x) '' interior K ⊆ K := by
        rintro _ ⟨x, hx, rfl⟩
        exact hK.1 hi_K (interior_subset hx) (by linarith) hε_pos.le (by ring)
      have hop : IsOpen ((fun x : Fin d → ℝ => (1 - ε) • i + ε • x) '' interior K) :=
        ((Homeomorph.addLeft ((1 - ε) • i)).isOpenMap.comp (isOpenMap_smul₀ hε_pos.ne')) _ isOpen_interior
      exact interior_maximal hsub hop ⟨w, hw_int, rfl⟩
    exact hconv
  have hΩ_dist : ∀ t ∈ Ω, ‖t - i‖ < δ := by
    rintro _ ⟨w, hw, rfl⟩
    have hcalc : φ w - i = ε • (w - i) := by
      dsimp [φ]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [hcalc, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
    have hwi : ‖w - i‖ < M := by
      have h1 : ‖w - w₁‖ < r₂ := by rwa [← dist_eq_norm, ← Metric.mem_ball]
      have htri : ‖w - i‖ ≤ ‖w - w₁‖ + ‖w₁ - i‖ := by
        simpa using norm_sub_le_norm_sub_add_norm_sub w w₁ i
      linarith
    calc ε * ‖w - i‖ ≤ (δ / (2 * M)) * M := by
          have hle : ε ≤ δ / (2 * M) := min_le_right _ _
          nlinarith [norm_nonneg (w - i)]
      _ = δ / 2 := by field_simp
      _ < δ := by linarith
  refine ⟨Ω, bad, hΩ_open, hΩ_sub, hΩ_ne, ?_, ?_⟩
  · intro j hjC hij hqnot hbad
    have hjNH : j ∈ NH := Finset.mem_filter.mpr ⟨hjC, hij, hqnot⟩
    refine ⟨hΩ_open, hΩ_sub, hΩ_ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      have hdt := hδ t (hΩ_dist t ht)
      constructor
      · intro hmem
        rcases Set.mem_add.mp hmem with ⟨u, hu, a, ha, hEq⟩
        have hsub : t + i - a = u := by
          calc t + i - a = (u + a) - a := by rw [← hEq]
            _ = u := by abel
        exact hdt.1 a (Finset.mem_coe.mp ha) (hsub.symm ▸ interior_subset hu)
      · intro hmem
        rcases Set.mem_add.mp hmem with ⟨u, hu, a, ha, hEq⟩
        have hsub : t + j - a = u := by
          calc t + j - a = (u + a) - a := by rw [← hEq]
            _ = u := by abel
        by_cases hai : a = i
        · rw [hai] at hsub
          rcases ht with ⟨w, hw, rfl⟩
          have hwU1 : w ∈ U₁ := hball_w₁ hw
          have hwi_ne : w - i ≠ 0 := by
            intro h0
            have : w = i := sub_eq_zero.mp h0
            exact frontier_not_mem_interior hK (hC hi) (this ▸ hU₀_sub (hU₁_sub hwU1))
          have hcalc : j + ε • (w - i) = φ w + j - i := by
            dsimp [φ]; rw [sub_smul, one_smul, smul_sub]; abel
          have hlit : Illuminates K (w - i) j := ⟨hwi_ne, ε, hε_pos, by rw [hcalc, hsub]; exact hu⟩
          exact hU₁_avoid j hjNH hbad w hwU1 hlit
        · exact hdt.2.1 j hjNH a (Finset.mem_coe.mp ha) hai (hsub.symm ▸ interior_subset hu)
    · intro t ht l hl a ha c hc hai hci hca
      exact (hδ t (hΩ_dist t ht)).2.2.1 a ha c hc hai hci hca l hl
    · intro t ht a ha c hc hia hca hci
      exact (hδ t (hΩ_dist t ht)).2.2.2.1 a ha c hc hia hca hci
    · intro t ht l hl d0 hd0 e0 he0 c0 hc0 a0 ha0 hdc hde hec
      exact (hδ t (hΩ_dist t ht)).2.2.2.2.1 d0 hd0 e0 he0 c0 hc0 a0 ha0 hdc hde hec l hl
    · intro t ht a ha hja hai
      exact (hδ t (hΩ_dist t ht)).2.2.2.2.2.1 j hjNH a ha hja hai
    · intro t ht l hl d0 hd0 e0 he0 a0 ha0 hda hde hea
      exact (hδ t (hΩ_dist t ht)).2.2.2.2.2.2 j hjNH d0 hd0 e0 he0 a0 ha0 hda hde hea l hl
  · rintro _ ⟨w, hw, rfl⟩ j hjC hij hjc f hf
    have hjS : j ∈ Scomp := Finset.mem_filter.mpr ⟨hjC, hij, hjc⟩
    have hfw : f i < f w := hU₀_gap w (hU₁_sub (hball_w₁ hw)) j hjS f hf
    have hcalc : f (φ w) = f i + ε * (f w - f i) := by
      have : φ w = i + ε • (w - i) := by
        dsimp [φ]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [this, affine_map_add_smul_sub]
    rw [hcalc]
    nlinarith

end HadwigerCommonVertex.SidesGeom
