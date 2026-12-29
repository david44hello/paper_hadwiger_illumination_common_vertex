-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerCommonVertex.MidpointRoles

/-!
# Section 2 (Lemma 2.4): Supporting Slacks and Exclusive Patches

Proves Lemma 2.4 (`\label{lem:patch}`) of version 1 of the paper:
1. `lemma_supporting_slack`: Under `NonDomination K Z C`, for every `i ∈ C` and `a ∈ Z \ {i}`,
   there exists a supporting slack `g : (Fin d → ℝ) →ᵃ[ℝ] ℝ` with `g ≥ 0` on `K`, `g(i) = 0`,
   `g(a) > 0`, and `2 • i - a ∉ K`.
2. `lemma_exclusive_patch`: For any `ij ∈ E(H)` (and its multi-neighbor refinement near `i`),
   there exists a nonempty open patch `Ω ⊆ interior K` arbitrarily close to `(1 - ε) i + ε j`
   (or `i`) satisfying exclusivity (2a), start-role / cycle-suppression / two-predecessor
   exclusions (2b), and the `deg_H(j) ≤ 2` exclusion (3).
-/

open MeasureTheory Set Finset Filter
open scoped Pointwise Classical Topology

@[expose] public section

namespace HadwigerCommonVertex.Patches

open HadwigerCommonVertex.MidpointRoles

variable {d : ℕ}

/-- A supporting slack at `i` positive at `a`: affine `g` with `g ≥ 0` on `K`, `g(i) = 0`,
`g(a) > 0`. -/
def IsSupportingSlack (K : Set (Fin d → ℝ)) (g : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (i a : Fin d → ℝ) : Prop :=
  (∀ x ∈ K, 0 ≤ g x) ∧ g i = 0 ∧ 0 < g a

private theorem frontier_mem_body {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {x : Fin d → ℝ} (hx : x ∈ frontier K) : x ∈ K :=
  HadwigerNoTriple.IsConvexBody.frontier_subset (isConvexBody_iff_nt.mp hK) hx

private theorem frontier_not_interior {K : Set (Fin d → ℝ)}
    {x : Fin d → ℝ} (hx : x ∈ frontier K) : x ∉ interior K :=
  (show x ∈ closure K \ interior K from hx).2

private theorem patch_step {V : Set (Fin d → ℝ)} (hV : IsOpen V)
    {x : Fin d → ℝ} (hx : x ∈ V) (y : Fin d → ℝ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ x + r • (y - x) ∈ V := by
  have hc : Continuous (fun r : ℝ => x + r • (y - x)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ho : IsOpen {r : ℝ | x + r • (y - x) ∈ V} := hV.preimage hc
  have hz : (0 : ℝ) ∈ {r : ℝ | x + r • (y - x) ∈ V} := by
    simpa using hx
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho 0 hz
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hε (show (0 : ℝ) < 1 by norm_num))
  refine ⟨r, hr, (lt_min_iff.mp hr').2, hsub ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr]
  exact (lt_min_iff.mp hr').1

private theorem patch_combo (x y : Fin d → ℝ) (r : ℝ) :
    x + r • (y - x) = (1 - r) • x + r • y := by
  rw [smul_sub, sub_smul, one_smul]
  simp only [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

private theorem interior_meets {K V : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {x : Fin d → ℝ} (hx : x ∈ K) (hV : IsOpen V) (hxV : x ∈ V) :
    (V ∩ interior K).Nonempty := by
  obtain ⟨y, hy⟩ := hK.2.2
  obtain ⟨r, hr, hr1, hmem⟩ := patch_step hV hxV y
  rw [patch_combo] at hmem
  let z := (1 - r) • x
  let W : Set (Fin d → ℝ) := {p | r⁻¹ • (p - z) ∈ interior K}
  have hc : Continuous (fun p : Fin d → ℝ => r⁻¹ • (p - z)) := by
    have hs : Continuous (fun _ : Fin d → ℝ => r⁻¹) := continuous_const
    have hp : Continuous (fun p : Fin d → ℝ => p - z) :=
      continuous_id.sub continuous_const
    exact hs.smul hp
  have ho : IsOpen W := isOpen_interior.preimage hc
  have hw : z + r • y ∈ W := by
    change r⁻¹ • (z + r • y - z) ∈ interior K
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    exact hy
  refine ⟨z + r • y, hmem, ?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (ho.mem_nhds hw)
  intro p hp
  change r⁻¹ • (p - z) ∈ interior K at hp
  have hh := hK.1 hx (interior_subset hp)
    (sub_nonneg.mpr hr1.le) hr.le (sub_add_cancel (1 : ℝ) r)
  change z + r • (r⁻¹ • (p - z)) ∈ K at hh
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_comm z, sub_add_cancel] at hh
  exact hh

private theorem affine_add (f : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (v x : Fin d → ℝ) :
    f (v + x) = f.linear v + f x := by
  exact f.map_vadd x v

private theorem affine_move (f : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (x v : Fin d → ℝ) (r : ℝ) :
    f (x + r • v) = f x + r * f.linear v := by
  rw [add_comm x, affine_add, map_smul, smul_eq_mul, add_comm]

private theorem affine_shift (f : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (x a b : Fin d → ℝ) (r : ℝ) :
    f (x + r • (a - b)) = f x + r * (f a - f b) := by
  have hab := affine_add f (a - b) b
  rw [sub_add_cancel] at hab
  have hv : f.linear (a - b) = f a - f b := by
    linarith only [hab]
  rw [affine_move, hv]

private theorem affine_translate (f : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (x a b : Fin d → ℝ) :
    f (x + a - b) = f x + f a - f b := by
  rw [add_sub_assoc, ← one_smul ℝ (a - b), affine_shift, one_mul, add_sub_assoc]

private theorem affine_cont (f : (Fin d → ℝ) →ᵃ[ℝ] ℝ) : Continuous f := by
  have he : (fun x => f x) = (fun x => f.linear x + f 0) := by
    funext x
    simpa only [add_zero] using affine_add f x 0
  change Continuous (fun x => f x)
  rw [he]
  exact f.linear.continuous_of_finiteDimensional.add continuous_const

private theorem separate_ray {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {i v : Fin d → ℝ} (hi : i ∈ frontier K) (hv : v ≠ 0)
    (hnot : ¬ Illuminates K v i) :
    ∃ L : (Fin d → ℝ) →L[ℝ] ℝ, ∃ c : ℝ,
      (∀ x ∈ interior K, L x < c) ∧
      ∀ r : ℝ, 0 ≤ r → c ≤ L (i + r • v) := by
  let R : Set (Fin d → ℝ) := {x | ∃ r : ℝ, 0 ≤ r ∧ x = i + r • v}
  have hR : Convex ℝ R := by
    rintro x ⟨r, hr, rfl⟩ y ⟨s, hs, rfl⟩ a b ha hb hab
    refine ⟨a * r + b * s, add_nonneg (mul_nonneg ha hr) (mul_nonneg hb hs), ?_⟩
    simp only [smul_add, smul_smul, add_smul]
    rw [add_add_add_comm, ← add_smul, hab, one_smul]
  have hdj : Disjoint (interior K) R := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨r, hr, rfl⟩
    rcases hr.eq_or_lt with hr0 | hrpos
    · subst r
      rw [zero_smul, add_zero] at hx
      exact frontier_not_interior hi hx
    · exact hnot ⟨hv, r, hrpos, hx⟩
  have hconv : Convex ℝ (interior K) := hK.1.interior
  have hopen : IsOpen (interior K) := isOpen_interior
  have hsep : ∃ L : (Fin d → ℝ) →L[ℝ] ℝ, ∃ c : ℝ,
      (∀ x ∈ interior K, L x < c) ∧ ∀ y ∈ R, c ≤ L y := by
    apply geometric_hahn_banach_open <;> assumption
  obtain ⟨L, c, hleft, hright⟩ := hsep
  exact ⟨L, c, hleft, fun r hr => hright _ ⟨r, hr, rfl⟩⟩

/-- **Lemma 2.4(1) (`\label{lem:patch}`):** Supporting slack existence and `2 • i - a ∉ K`. -/
theorem lemma_supporting_slack (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Q C : Finset (Fin d → ℝ)}
    (hQ : (Q : Set (Fin d → ℝ)) ⊆ frontier K)
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hDisj : Disjoint Q C)
    (hND : NonDomination K (C ∪ Q) C)
    {i a : Fin d → ℝ} (hi : i ∈ C) (ha : a ∈ C ∪ Q) (hai : a ≠ i) :
    (∃ g : (Fin d → ℝ) →ᵃ[ℝ] ℝ, IsSupportingSlack K g i a) ∧ (2 : ℝ) • i - a ∉ K := by
  obtain ⟨v, ⟨hv, s, hs, has⟩, hn⟩ := hND i hi a ha hai
  obtain ⟨L, c, hleft, hright⟩ := separate_ray hK (hC hi) hv hn
  have hiL : c ≤ L i := by
    simpa using hright 0 le_rfl
  have hbound (x : Fin d → ℝ) (hx : x ∈ K) : L x ≤ L i := by
    apply le_of_not_gt
    intro h
    have ho : IsOpen {y | L i < L y} := isOpen_lt continuous_const L.continuous
    obtain ⟨y, hy, hyK⟩ := interior_meets hK hx ho h
    exact (not_lt_of_ge ((hleft y hyK).le.trans hiL)) hy
  have haL : L a < L i := by
    have hh := (hleft _ has).trans_le (hright s hs.le)
    rw [map_add, map_add] at hh
    linarith only [hh]
  let g : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
    ⟨fun x => L i - L x, -L.toLinearMap, by
      intro x v
      change L i - L (v + x) = -(L v) + (L i - L x)
      rw [map_add]
      linarith⟩
  constructor
  · refine ⟨g, ?_, ?_, ?_⟩
    · intro x hx
      change 0 ≤ L i - L x
      exact sub_nonneg.mpr (hbound x hx)
    · change L i - L i = 0
      exact sub_self _
    · change 0 < L i - L a
      exact sub_pos.mpr haL
  · intro hm
    have hb := hbound _ hm
    rw [map_sub, map_smul, smul_eq_mul] at hb
    linarith only [hb, haL]

/-- Bundle of patch exclusions at `t ∈ Ω` for an edge `ij ∈ E(H)` from Lemma 2.4(2). -/
def PatchExclusionsHold (K : Set (Fin d → ℝ)) (Q C : Finset (Fin d → ℝ))
    (i j : Fin d → ℝ) (Ω : Set (Fin d → ℝ)) : Prop :=
  IsOpen Ω ∧ Ω ⊆ interior K ∧ Ω.Nonempty ∧
  -- (2a) Exclusivity of `t + i` and `t + j`
  (∀ t ∈ Ω,
    t + i ∉ interior K + (((C ∪ Q).erase i : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ∧
    t + j ∉ interior K + (((C ∪ Q).erase j : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) ∧
  -- (2b-i) `i` cannot start a charged pair `i → a` originating from `c → a → i` (`c ≠ i`) at `s = t + l(a - i)`
  (∀ t ∈ Ω, ∀ l : ℕ, 1 ≤ l → ∀ a ∈ C, ∀ c ∈ C, a ≠ i → c ≠ i → c ≠ a →
    t + (l : ℝ) • (a - i) + a - c ∉ interior K) ∧
  -- (2b-ii) `i` cannot extend an arrow `a → b` with predecessor `c → a` (`c ≠ i`) at `t`
  (∀ t ∈ Ω, ∀ a ∈ C, ∀ c ∈ C, AreCompatible K i a → AreCompatible K c a → c ≠ i →
    t + a - c ∉ interior K) ∧
  -- (2b-iii) `i` cannot be suppressed by a directed cycle `d → e → c → a → i` at `s = t + l(c - a)`
  (∀ t ∈ Ω, ∀ l : ℕ, 1 ≤ l → ∀ d0 ∈ C, ∀ e0 ∈ C, ∀ c0 ∈ C, ∀ a0 ∈ C,
    d0 ≠ c0 → AreCompatible K d0 e0 → AreCompatible K e0 c0 →
    let s := t + (l : ℝ) • (c0 - a0)
    ¬ (s + e0 - d0 ∈ interior K ∧ s + c0 - e0 ∈ interior K ∧ s + i - a0 ∈ interior K)) ∧
  -- (2b-iv) Start role at `j` cannot target `a ≠ i` (`f(t) + f(j) < 1` for some normalized `f` with `f(a)=1, f(i)=0`)
  (∀ t ∈ Ω, ∀ a ∈ C, AreCompatible K j a → a ≠ i →
    ∃ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ, IsNormalizedAffine K f a i ∧ f t + f j < 1) ∧
  -- (2b-v) Two-predecessor exclusion for `j → a` originating from `d0 → e0 → a → j → i` at `s = t + l(a - j)`
  (∀ t ∈ Ω, ∀ l : ℕ, 1 ≤ l → ∀ d0 ∈ C, ∀ e0 ∈ C, ∀ a0 ∈ C,
    d0 ≠ a0 → AreCompatible K d0 e0 → AreCompatible K e0 a0 →
    let s := t + (l : ℝ) • (a0 - j)
    ¬ (s + e0 - d0 ∈ interior K ∧ s + a0 - e0 ∈ interior K ∧ s + i - j ∈ interior K))

private theorem near_all {α β : Type*} {l : Filter α} {S : Finset β}
    {P : β → α → Prop} (h : ∀ b ∈ S, ∀ᶠ t in l, P b t) :
    ∀ᶠ t in l, ∀ b ∈ S, P b t := by
  induction S using Finset.induction_on with
  | empty =>
    exact Filter.Eventually.of_forall (by simp)
  | @insert b S hb ih =>
    have hs := ih (fun a ha => h a (Finset.mem_insert.mpr (Or.inr ha)))
    refine ((h b (Finset.mem_insert_self b S)).and hs).mono ?_
    intro t ht a ha
    rcases Finset.mem_insert.mp ha with hab | haS
    · subst a
      exact ht.1
    · exact ht.2 a haS

private theorem near_imp {α : Type*} {l : Filter α} {A : Prop} {P : α → Prop}
    (h : A → ∀ᶠ t in l, P t) : ∀ᶠ t in l, A → P t := by
  by_cases ha : A
  · exact (h ha).mono (fun _ ht _ => ht)
  · exact Filter.Eventually.of_forall (fun _ h' => (ha h').elim)

private theorem near_lt (f : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    {x : Fin d → ℝ} {r : ℝ} (h : f x < r) :
    ∀ᶠ t in 𝓝 x, f t < r := by
  have ho : IsOpen {t | f t < r} := isOpen_lt (affine_cont f) continuous_const
  exact ho.mem_nhds h

private theorem shift_cont (a b : Fin d → ℝ) :
    Continuous (fun t : Fin d → ℝ => t + a - b) :=
  (continuous_id.add continuous_const).sub continuous_const

private theorem near_outside {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {x a b : Fin d → ℝ} (h : x + a - b ∉ K) :
    ∀ᶠ t in 𝓝 x, t + a - b ∉ K := by
  have ho : IsOpen {t | t + a - b ∉ K} :=
    hK.2.1.isClosed.isOpen_compl.preimage (shift_cont a b)
  exact ho.mem_nhds h

private theorem compat_reverse {K : Set (Fin d → ℝ)}
    {x y : Fin d → ℝ} (h : AreCompatible K x y) : AreCompatible K y x := by
  obtain ⟨hne, v, hvx, hvy⟩ := h
  exact ⟨hne.symm, v, hvy, hvx⟩

private theorem incompatible_ends {K : Set (Fin d → ℝ)}
    {C : Finset (Fin d → ℝ)} (hTF : IsTriangleFree (compatGraph K C))
    {x y z : Fin d → ℝ} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : AreCompatible K x y) (hyz : AreCompatible K y z) :
    ¬ AreCompatible K x z :=
  hTF ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hxy hyz

private theorem no_midpoint (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C : Finset (Fin d → ℝ)}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hTF : IsTriangleFree (compatGraph K C))
    {x y z : Fin d → ℝ} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : AreCompatible K x y) (hzx : z ≠ x) (hzy : z ≠ y) :
    x + y - z ∉ K := by
  intro hm
  obtain ⟨hzx', hzy'⟩ :=
    lemma_midpoint_blocker hd hK (hC hx) (hC hy) (hC hz) hzx hzy hxy hm
  exact incompatible_ends hTF hz hx hy hzx' hxy hzy'

private theorem compat_normalized_lt {K : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) →ᵃ[ℝ] ℝ} {a i j : Fin d → ℝ}
    (hf : IsNormalizedAffine K f a i) (hij : AreCompatible K i j) :
    f j < 1 := by
  obtain ⟨v, ⟨_, r, hr, hir⟩, ⟨_, s, hs, hjs⟩⟩ := hij.2
  have hi' := (hf.2.1 _ hir).1
  have hj' := (hf.2.1 _ hjs).2
  rw [affine_move, hf.2.2.2] at hi'
  rw [affine_move] at hj'
  have hv : 0 < f.linear v := by
    apply lt_of_not_ge
    intro hn
    have hm := mul_nonpos_of_nonneg_of_nonpos hr.le hn
    linarith only [hi', hm]
  have hm := mul_pos hs hv
  linarith only [hj', hm]

private theorem near_charged {K : Set (Fin d → ℝ)}
    {i a c : Fin d → ℝ} (hi : i ∈ K)
    {g : (Fin d → ℝ) →ᵃ[ℝ] ℝ} (hg : IsSupportingSlack K g a c) :
    ∀ᶠ t in 𝓝 i, ∀ l : ℕ, 1 ≤ l →
      t + (l : ℝ) • (a - i) + a - c ∉ interior K := by
  have hnear : ∀ᶠ t in 𝓝 i, g t < g i + g c :=
    near_lt g (by linarith only [hg.2.2])
  refine hnear.mono ?_
  intro t ht l hl hm
  have hge := hg.1 _ (interior_subset hm)
  rw [affine_translate, affine_shift, hg.2.1, zero_sub, mul_neg] at hge
  have hl' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hmul := mul_le_mul_of_nonneg_right hl' (hg.1 i hi)
  linarith only [ht, hge, hmul]

private theorem near_cycle {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {C : Finset (Fin d → ℝ)}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hTF : IsTriangleFree (compatGraph K C))
    (i : Fin d → ℝ) {x y z a : Fin d → ℝ}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (ha : a ∈ C)
    (hxz : x ≠ z) (hxy : AreCompatible K x y) (hyz : AreCompatible K y z) :
    ∀ᶠ t in 𝓝 i, ∀ l : ℕ, 1 ≤ l →
      let s := t + (l : ℝ) • (z - a)
      ¬ (s + y - x ∈ interior K ∧ s + z - y ∈ interior K ∧
         s + i - a ∈ interior K) := by
  obtain ⟨f, hf⟩ := exists_normalizedAffine_of_not_areCompatible hK
    (hC hx) (hC hz) hxz (incompatible_ends hTF hx hy hz hxy hyz)
  have hfa := (hf.1 a (frontier_mem_body hK (hC ha))).1
  have hb : ∀ᶠ t in 𝓝 i, f i - f a < 1 / 2 → f t < f a + 1 / 2 := by
    apply near_imp
    intro h
    exact near_lt f (by linarith only [h])
  refine hb.mono ?_
  intro t ht l hl
  let s := t + (l : ℝ) • (z - a)
  change ¬ (s + y - x ∈ interior K ∧ s + z - y ∈ interior K ∧
    s + i - a ∈ interior K)
  rintro ⟨hm₁, hm₂, hm₃⟩
  have h₁ := (hf.2.1 _ hm₁).1
  have h₂ := (hf.2.1 _ hm₂).1
  have h₃ := (hf.2.1 _ hm₃).2
  rw [affine_translate, hf.2.2.1] at h₁
  rw [affine_translate, hf.2.2.2] at h₂
  rw [affine_translate] at h₃
  have hs : (1 : ℝ) / 2 < f s := by
    linarith only [h₁, h₂]
  have hsmall : f i - f a < 1 / 2 := by
    linarith only [hs, h₃]
  have ht' := ht hsmall
  have hl' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hmul := mul_le_mul_of_nonneg_right hl' hfa
  dsimp only [s] at hs
  rw [affine_shift, hf.2.2.2, zero_sub, mul_neg] at hs
  linarith only [hs, ht', hmul]

private theorem near_target {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {C : Finset (Fin d → ℝ)}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hTF : IsTriangleFree (compatGraph K C))
    {i j a : Fin d → ℝ} (hi : i ∈ C) (hj : j ∈ C) (ha : a ∈ C)
    (hij : AreCompatible K i j) (hja : AreCompatible K j a) (hai : a ≠ i) :
    ∀ᶠ t in 𝓝 i, ∃ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ,
      IsNormalizedAffine K f a i ∧ f t + f j < 1 := by
  have hn := incompatible_ends hTF ha hj hi
    (compat_reverse hja) (compat_reverse hij)
  obtain ⟨f, hf⟩ :=
    exists_normalizedAffine_of_not_areCompatible hK (hC ha) (hC hi) hai hn
  have hj' := compat_normalized_lt hf hij
  have hb : f i < 1 - f j := by
    linarith only [hf.2.2.2, hj']
  refine (near_lt f hb).mono ?_
  intro t ht
  exact ⟨f, hf, by linarith only [ht]⟩

private def Prepared (K : Set (Fin d → ℝ)) (Q C : Finset (Fin d → ℝ))
    (i j t : Fin d → ℝ) : Prop :=
  (∀ a ∈ C ∪ Q, a ≠ i → t + i - a ∉ K) ∧
  (∀ a ∈ C ∪ Q, a ≠ j → a ≠ i → t + j - a ∉ K) ∧
  (∀ a ∈ C, ∀ c ∈ C, c ≠ a → ∀ l : ℕ, 1 ≤ l →
    t + (l : ℝ) • (a - i) + a - c ∉ interior K) ∧
  (∀ a ∈ C, ∀ c ∈ C, AreCompatible K i a → AreCompatible K c a → c ≠ i →
    t + a - c ∉ interior K) ∧
  (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, ∀ a ∈ C,
    x ≠ z → AreCompatible K x y → AreCompatible K y z →
    ∀ l : ℕ, 1 ≤ l →
      let s := t + (l : ℝ) • (z - a)
      ¬ (s + y - x ∈ interior K ∧ s + z - y ∈ interior K ∧
         s + i - a ∈ interior K)) ∧
  (∀ a ∈ C, AreCompatible K j a → a ≠ i →
    ∃ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ, IsNormalizedAffine K f a i ∧ f t + f j < 1)

set_option maxHeartbeats 800000 in
private theorem near_prepared (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Q C : Finset (Fin d → ℝ)}
    (hQ : (Q : Set (Fin d → ℝ)) ⊆ frontier K)
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hDisj : Disjoint Q C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hND : NonDomination K (C ∪ Q) C)
    {i j : Fin d → ℝ} (hi : i ∈ C) (hj : j ∈ C)
    (hij : AreCompatible K i j) (hunblk : ∀ q ∈ Q, i + j - q ∉ K) :
    ∀ᶠ t in 𝓝 i, Prepared K Q C i j t := by
  unfold Prepared
  apply Filter.Eventually.and
  · apply near_all
    intro a ha
    apply near_imp
    intro hai
    have hn := (lemma_supporting_slack hd hK hQ hC hDisj hND hi ha hai).2
    have hno : i + i - a ∉ K := by
      simpa only [two_smul] using hn
    exact near_outside hK hno
  apply Filter.Eventually.and
  · apply near_all
    intro a ha
    apply near_imp
    intro haj
    apply near_imp
    intro hai
    apply near_outside hK
    rcases Finset.mem_union.mp ha with haC | haQ
    · exact no_midpoint hd hK hC hTF hi hj haC hij hai haj
    · exact hunblk a haQ
  apply Filter.Eventually.and
  · apply near_all
    intro a ha
    apply near_all
    intro c hc
    apply near_imp
    intro hca
    have hc' : c ∈ C ∪ Q := Finset.mem_union.mpr (Or.inl hc)
    obtain ⟨g, hg⟩ := (lemma_supporting_slack hd hK hQ hC hDisj hND ha hc' hca).1
    exact near_charged (frontier_mem_body hK (hC hi)) hg
  apply Filter.Eventually.and
  · apply near_all
    intro a ha
    apply near_all
    intro c hc
    apply near_imp
    intro hia
    apply near_imp
    intro hca
    apply near_imp
    intro hci
    have hn := no_midpoint hd hK hC hTF hi ha hc hia hci hca.1
    exact (near_outside hK hn).mono (fun _ ht hm => ht (interior_subset hm))
  apply Filter.Eventually.and
  · apply near_all
    intro x hx
    apply near_all
    intro y hy
    apply near_all
    intro z hz
    apply near_all
    intro a ha
    apply near_imp
    intro hxz
    apply near_imp
    intro hxy
    apply near_imp
    intro hyz
    exact near_cycle hK hC hTF i hx hy hz ha hxz hxy hyz
  · apply near_all
    intro a ha
    apply near_imp
    intro hja
    apply near_imp
    intro hai
    exact near_target hK hC hTF hi hj ha hij hja hai

private theorem common_neighborhood (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Q C : Finset (Fin d → ℝ)}
    (hQ : (Q : Set (Fin d → ℝ)) ⊆ frontier K)
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hDisj : Disjoint Q C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hND : NonDomination K (C ∪ Q) C)
    {i : Fin d → ℝ} (hi : i ∈ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : Set (Fin d → ℝ), IsOpen V ∧ i ∈ V ∧
      ∀ t ∈ V, ‖t - i‖ < δ ∧
        ∀ j ∈ C, AreCompatible K i j → (∀ q ∈ Q, i + j - q ∉ K) →
          Prepared K Q C i j t := by
  have hsmall : ∀ᶠ t in 𝓝 i, ‖t - i‖ < δ := by
    have ho : IsOpen {t : Fin d → ℝ | ‖t - i‖ < δ} :=
      isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    exact ho.mem_nhds (by simpa using hδ)
  have hall : ∀ᶠ t in 𝓝 i, ∀ j ∈ C, AreCompatible K i j →
      (∀ q ∈ Q, i + j - q ∉ K) → Prepared K Q C i j t := by
    apply near_all
    intro j hj
    apply near_imp
    intro hij
    apply near_imp
    intro hunblk
    exact near_prepared hd hK hQ hC hDisj hTF hND hi hj hij hunblk
  let S : Set (Fin d → ℝ) := {t | ‖t - i‖ < δ ∧
    ∀ j ∈ C, AreCompatible K i j → (∀ q ∈ Q, i + j - q ∉ K) →
      Prepared K Q C i j t}
  have hiS : i ∈ interior S := mem_interior_iff_mem_nhds.mpr (hsmall.and hall)
  exact ⟨interior S, isOpen_interior, hiS, fun _ ht => interior_subset ht⟩

private theorem not_output_sum {K : Set (Fin d → ℝ)} {Z : Finset (Fin d → ℝ)}
    {t x : Fin d → ℝ}
    (h : ∀ a ∈ Z, a ≠ x → t + x - a ∉ interior K) :
    t + x ∉ interior K + ((Z.erase x : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
  intro hm
  obtain ⟨u, hu, a, ha, he⟩ := Set.mem_add.mp hm
  have ha' : a ∈ Z.erase x := Finset.mem_coe.mp ha
  obtain ⟨hne, haZ⟩ := Finset.mem_erase.mp ha'
  apply h a haZ hne
  rw [← he, add_sub_cancel_right]
  exact hu

private theorem assemble_patch {K : Set (Fin d → ℝ)}
    {Q C : Finset (Fin d → ℝ)} {i j : Fin d → ℝ} {Ω : Set (Fin d → ℝ)}
    (hj : j ∈ C) (ho : IsOpen Ω) (hsub : Ω ⊆ interior K) (hne : Ω.Nonempty)
    (hp : ∀ t ∈ Ω, Prepared K Q C i j t)
    (hex : ∀ t ∈ Ω, t + j - i ∉ interior K) :
    PatchExclusionsHold K Q C i j Ω := by
  refine ⟨ho, hsub, hne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨hi', hj', _⟩ := hp t ht
    constructor
    · apply not_output_sum
      intro a ha hai hm
      exact hi' a ha hai (interior_subset hm)
    · apply not_output_sum
      intro a ha haj
      by_cases hai : a = i
      · subst a
        exact hex t ht
      · exact fun hm => hj' a ha haj hai (interior_subset hm)
  · intro t ht l hl a ha c hc _ _ hca
    exact (hp t ht).2.2.1 a ha c hc hca l hl
  · intro t ht a ha c hc hia hca hci
    exact (hp t ht).2.2.2.1 a ha c hc hia hca hci
  · intro t ht l hl x hx y hy z hz a ha hxz hxy hyz
    exact (hp t ht).2.2.2.2.1 x hx y hy z hz a ha hxz hxy hyz l hl
  · intro t ht a ha hja hai
    exact (hp t ht).2.2.2.2.2 a ha hja hai
  · intro t ht l hl x hx y hy a ha hxa hxy hya
    exact (hp t ht).2.2.2.2.1 x hx y hy a ha j hj hxa hxy hya l hl

private theorem move_past_neighbor {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {i j : Fin d → ℝ} (hi : i ∈ K) (hj : j ∈ K)
    {g : (Fin d → ℝ) →ᵃ[ℝ] ℝ} (hg : IsSupportingSlack K g j i)
    {V : Set (Fin d → ℝ)} (hV : IsOpen V) (hiV : i ∈ V) :
    ∃ x ∈ V, x ∈ K ∧ x + j - i ∉ K := by
  obtain ⟨r, hr, hr1, hmem⟩ := patch_step hV hiV j
  refine ⟨i + r • (j - i), hmem, ?_, ?_⟩
  · rw [patch_combo]
    exact hK.1 hi hj (sub_nonneg.mpr hr1.le) hr.le (sub_add_cancel (1 : ℝ) r)
  · intro hm
    have hge := hg.1 _ hm
    rw [affine_translate, affine_shift, hg.2.1, zero_sub, mul_neg] at hge
    have hpos := mul_pos hr hg.2.2
    linarith only [hge, hpos]

/-- **Lemma 2.4(2) (`\label{lem:patch}`):** Existence of an open patch `Ω ⊆ interior K`
satisfying all exclusions of Lemma 2.4(2) for any edge `ij ∈ E(H)`, arbitrarily close to `i`
(in particular intersecting any open neighborhood of `i`). -/
theorem lemma_exclusive_patch (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Q C : Finset (Fin d → ℝ)}
    (hQ : (Q : Set (Fin d → ℝ)) ⊆ frontier K)
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hDisj : Disjoint Q C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hND : NonDomination K (C ∪ Q) C)
    {i j : Fin d → ℝ} (hi : i ∈ C) (hj : j ∈ C)
    (hij : AreCompatible K i j) (hunblk : ∀ q ∈ Q, i + j - q ∉ K) :
    ∀ δ : ℝ, 0 < δ →
      ∃ Ω : Set (Fin d → ℝ),
        PatchExclusionsHold K Q C i j Ω ∧ ∀ t ∈ Ω, ‖t - i‖ < δ := by
  intro δ hδ
  obtain ⟨V, hVo, hiV, hgood⟩ :=
    common_neighborhood hd hK hQ hC hDisj hTF hND hi hδ
  have hi' : i ∈ C ∪ Q := Finset.mem_union.mpr (Or.inl hi)
  obtain ⟨g, hg⟩ :=
    (lemma_supporting_slack hd hK hQ hC hDisj hND hj hi' hij.1).1
  obtain ⟨x, hxV, hxK, hxout⟩ := move_past_neighbor hK
    (frontier_mem_body hK (hC hi)) (frontier_mem_body hK (hC hj)) hg hVo hiV
  let W : Set (Fin d → ℝ) := V ∩ {t | t + j - i ∉ K}
  have hWo : IsOpen W :=
    hVo.inter (hK.2.1.isClosed.isOpen_compl.preimage (shift_cont j i))
  have hxW : x ∈ W := ⟨hxV, hxout⟩
  have hne := interior_meets hK hxK hWo hxW
  refine ⟨W ∩ interior K, ?_, ?_⟩
  · apply assemble_patch hj (hWo.inter isOpen_interior) (fun _ ht => ht.2) hne
    · intro t ht
      exact (hgood t ht.1.1).2 j hj hij hunblk
    · intro t ht hm
      exact ht.1.2 (interior_subset hm)
  · intro t ht
    exact (hgood t ht.1.1).1

private theorem unique_shift_neighbor {K : Set (Fin d → ℝ)}
    {C : Finset (Fin d → ℝ)}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hTF : IsTriangleFree (compatGraph K C))
    {i j b t : Fin d → ℝ}
    (hi : i ∈ C) (hj : j ∈ C) (hb : b ∈ C)
    (hij : AreCompatible K i j) (hib : AreCompatible K i b)
    (ht : t ∈ interior K) (hj' : t + j - i ∈ interior K)
    (hb' : t + b - i ∈ interior K) : j = b := by
  by_contra hne
  have hv : t - i ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    subst t
    exact frontier_not_interior (hC hi) ht
  have light (x : Fin d → ℝ) (hx : t + x - i ∈ interior K) :
      Illuminates K (t - i) x := by
    refine ⟨hv, 1, one_pos, ?_⟩
    rw [one_smul, ← add_sub_assoc, add_comm x t]
    exact hx
  have hjb : AreCompatible K j b :=
    ⟨hne, t - i, light j hj', light b hb'⟩
  exact incompatible_ends hTF hj hi hb (compat_reverse hij) hib hjb

/-- **Multi-neighbor patch refinement** (used in Theorem 1.4(1), Prop 4.2 Case B/C, and §5.4):
near any `i ∈ C`, there is a nonempty open patch `Ω ⊆ interior K` (within distance `δ` of `i`)
on which `i` and all but at most one `H`-neighbor `j` of `i` satisfy `PatchExclusionsHold K Q C i j Ω`. -/
theorem lemma_multi_neighbor_patch (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Q C : Finset (Fin d → ℝ)}
    (hQ : (Q : Set (Fin d → ℝ)) ⊆ frontier K)
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hDisj : Disjoint Q C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hND : NonDomination K (C ∪ Q) C)
    {i : Fin d → ℝ} (hi : i ∈ C) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Ω : Set (Fin d → ℝ)) (bad : Option (Fin d → ℝ)),
      IsOpen Ω ∧ Ω ⊆ interior K ∧ Ω.Nonempty ∧ (∀ t ∈ Ω, ‖t - i‖ < δ) ∧
      ∀ j ∈ C, AreCompatible K i j → (∀ q ∈ Q, i + j - q ∉ K) →
        (∀ b, bad = some b → j ≠ b) →
        PatchExclusionsHold K Q C i j Ω := by
  obtain ⟨V, hVo, hiV, hgood⟩ :=
    common_neighborhood hd hK hQ hC hDisj hTF hND hi hδ
  let U := V ∩ interior K
  have hUo : IsOpen U := hVo.inter isOpen_interior
  have hUsub : U ⊆ interior K := fun _ ht => ht.2
  have hUne : U.Nonempty :=
    interior_meets hK (frontier_mem_body hK (hC hi)) hVo hiV
  have hUdist : ∀ t ∈ U, ‖t - i‖ < δ := fun t ht => (hgood t ht.1).1
  by_cases hex : ∃ b ∈ C, AreCompatible K i b ∧
      (∀ q ∈ Q, i + b - q ∉ K) ∧ ∃ t ∈ U, t + b - i ∈ interior K
  · obtain ⟨b, hb, hib, _, t₀, ht₀, hb₀⟩ := hex
    let Ω : Set (Fin d → ℝ) := U ∩ {t | t + b - i ∈ interior K}
    have hΩo : IsOpen Ω :=
      hUo.inter (isOpen_interior.preimage (shift_cont b i))
    have hΩsub : Ω ⊆ interior K := fun _ ht => hUsub ht.1
    have hΩne : Ω.Nonempty := ⟨t₀, ht₀, hb₀⟩
    refine ⟨Ω, some b, hΩo, hΩsub, hΩne, ?_, ?_⟩
    · intro t ht
      exact hUdist t ht.1
    · intro j hj hij hunblk hbad
      apply assemble_patch hj hΩo hΩsub hΩne
      · intro t ht
        exact (hgood t ht.1.1).2 j hj hij hunblk
      · intro t ht hj'
        exact hbad b rfl (unique_shift_neighbor hC hTF hi hj hb hij hib
          (hΩsub ht) hj' ht.2)
  · refine ⟨U, none, hUo, hUsub, hUne, hUdist, ?_⟩
    intro j hj hij hunblk _
    apply assemble_patch hj hUo hUsub hUne
    · intro t ht
      exact (hgood t ht.1).2 j hj hij hunblk
    · intro t ht hj'
      exact hex ⟨j, hj, hij, hunblk, t, ht, hj'⟩

end HadwigerCommonVertex.Patches
