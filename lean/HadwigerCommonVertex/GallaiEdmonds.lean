-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerCommonVertex.Defs

/-!
# Self-Contained Tutte–Berge Formula and Gallai–Edmonds Decomposition

Proves Step 1 of Section 3 of version 1 of the paper on any finite simple graph `G`:
- `tutte_berge`: `2 * maxMatchingSize G + odd(G - S) ≤ |V| + |S|` for every `S ⊆ V`, with
  equality for some `S` (attained by `geNeighbors G`).
- `gallai_edmonds_structure`: Partition `V = E ⊔ A ⊔ R` (`geExposable`, `geNeighbors`,
  `geRemainder`) where every component of `G[E]` is odd and factor-critical, no edge joins
  `E` to `R`, `G[R]` has a perfect matching, `A` matches injectively into the components of
  `G[E]`, and `2 * maxMatchingSize G + odd(G[E]) = |V| + |A|`.
- `minLights_eq_card_sub_maxMatchingSize`: For a triangle-free compatibility graph `G = compatGraph K C`,
  `m(C) = |C| - ν(G)`.
-/

open Set Finset
open scoped Classical

@[expose] public section

namespace HadwigerCommonVertex.GallaiEdmonds

section GraphTheory

variable {V : Type*} [Fintype V]

/-- Maximum matching size `ν(G)` of a finite simple graph `G`. -/
noncomputable def maxMatchingSize (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ M : Finset (Sym2 V), IsGraphMatching G M ∧ M.card = k}

/-- Every finite simple graph attains its maximum matching size. -/
theorem exists_isMaximumMatching (G : SimpleGraph V) :
    ∃ M : Finset (Sym2 V), IsMaximumMatching G M ∧ M.card = maxMatchingSize G := by
  let S : Set ℕ := {k : ℕ | ∃ M : Finset (Sym2 V), IsGraphMatching G M ∧ M.card = k}
  have hne : S.Nonempty := ⟨0, ∅, ⟨fun _ h => (Finset.notMem_empty _ h).elim,
    fun _ h => (Finset.notMem_empty _ h).elim⟩, rfl⟩
  have hbdd : BddAbove S := ⟨Fintype.card (Sym2 V), by
    rintro k ⟨M, _, rfl⟩
    exact Finset.card_le_univ M⟩
  have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd
  rcases hmem with ⟨M, hM, hMcard⟩
  refine ⟨M, ⟨hM, fun M' hM' => ?_⟩, hMcard⟩
  rw [hMcard]
  exact le_csSup hbdd ⟨M', hM', rfl⟩

/-- A simple graph is factor-critical if deleting any single vertex leaves a graph with a
perfect matching. -/
def IsFactorCritical {W : Type*} (F : SimpleGraph W) : Prop :=
  ∀ w : W, HasPerfectMatching (F.induce {x : W | x ≠ w})

/-! ### Private Helpers: Matching Basics and Alternating-Path Exchange -/

private lemma card_subtype_eq_ncard {α : Type*} [Fintype α] (s : Set α) :
    Fintype.card s = s.ncard := by
  rw [← Nat.card_eq_fintype_card, Set.ncard_def, Nat.card_coe_set_eq]
  rfl

private lemma card_subtype_ne {α : Type*} [Fintype α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype]
  have h : Finset.univ.filter (fun x : α => x ≠ a) = Finset.univ.erase a := by
    ext x; simp [ne_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

private lemma card_saturated_eq_two_mul {W : Type*} [Fintype W]
    (G : SimpleGraph W) {M : Finset (Sym2 W)} (hM : IsGraphMatching G M) :
    (Finset.univ.filter (fun v : W => matchingSaturates M v)).card = 2 * M.card := by
  have hbi : Finset.univ.filter (fun v : W => matchingSaturates M v) =
      M.biUnion (fun e => Finset.univ.filter (fun v : W => v ∈ e)) := by
    ext v
    rw [Finset.mem_filter, Finset.mem_biUnion]
    simp [matchingSaturates]
  rw [hbi]
  rw [Finset.card_biUnion (fun e₁ he₁ e₂ he₂ hne => by
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hM.2 e₁ he₁ e₂ he₂ hne v (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2)]
  have h2 : ∀ e ∈ M, (Finset.univ.filter (fun v : W => v ∈ e)).card = 2 := by
    intro e he
    have hedge := hM.1 e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun h => G.loopless.irrefl a (h ▸ hedge)
      have hflt : Finset.univ.filter (fun v : W => v ∈ s(a, b)) = {a, b} := by
        ext v; simp [Sym2.mem_iff]
      rw [hflt, Finset.card_pair hab]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma two_mul_card_le_of_matching {W : Type*} [Fintype W]
    (G : SimpleGraph W) {M : Finset (Sym2 W)} (hM : IsGraphMatching G M) :
    2 * M.card ≤ Fintype.card W := by
  rw [← card_saturated_eq_two_mul G hM]
  exact Finset.card_le_univ _

private lemma two_mul_card_eq_of_perfect {W : Type*} [Fintype W]
    (G : SimpleGraph W) {M : Finset (Sym2 W)} (hM : IsPerfectGraphMatching G M) :
    2 * M.card = Fintype.card W := by
  have h := card_saturated_eq_two_mul G hM.1
  have hall : Finset.univ.filter (fun v : W => matchingSaturates M v) = Finset.univ := by
    ext v; simp [hM.2 v]
  rw [hall, Finset.card_univ] at h
  exact h.symm

private lemma isMaximumMatching_iff_card {W : Type*} [Fintype W]
    (G : SimpleGraph W) {M : Finset (Sym2 W)} :
    IsMaximumMatching G M ↔ IsGraphMatching G M ∧ M.card = maxMatchingSize G := by
  obtain ⟨M0, hM0, hM0card⟩ := exists_isMaximumMatching G
  constructor
  · intro hM
    exact ⟨hM.1, le_antisymm (hM0card ▸ hM0.2 M hM.1) (hM0card ▸ hM.2 M0 hM0.1)⟩
  · rintro ⟨hM, hcard⟩
    refine ⟨hM, fun M' hM' => ?_⟩
    rw [hcard, ← hM0card]
    exact hM0.2 M' hM'

private lemma matching_unique_partner {W : Type*}
    (G : SimpleGraph W) {M : Finset (Sym2 W)} (hM : IsGraphMatching G M)
    {u v w : W} (h1 : s(u, v) ∈ M) (h2 : s(u, w) ∈ M) : v = w := by
  have heq : s(u, v) = s(u, w) := by
    by_contra hne
    exact hM.2 _ h1 _ h2 hne u (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1', h2'⟩
  · exact h
  · exfalso
    have hloop : G.Adj u u := by
      have := hM.1 _ h1; rwa [h2'] at this
    exact G.loopless.irrefl u hloop

private lemma matching_mem_iff_exists_partner {W : Type*}
    (G : SimpleGraph W) {M : Finset (Sym2 W)} (hM : IsGraphMatching G M) (u : W) :
    matchingSaturates M u ↔ ∃ w : W, s(u, w) ∈ M := by
  constructor
  · rintro ⟨e, heM, hue⟩
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · exact ⟨b, heM⟩
      · exact ⟨a, by rwa [Sym2.eq_swap]⟩
  · rintro ⟨w, hw⟩
    exact ⟨s(u, w), hw, Sym2.mem_mk_left _ _⟩

private noncomputable def matchPartner {W : Type*} (M : Finset (Sym2 W)) (v : W) : Option W :=
  if h : ∃ w : W, s(v, w) ∈ M then some h.choose else none

private lemma matchPartner_eq_some_iff {W : Type*}
    (G : SimpleGraph W) {M : Finset (Sym2 W)} (hM : IsGraphMatching G M) (u w : W) :
    matchPartner M u = some w ↔ s(u, w) ∈ M := by
  unfold matchPartner
  by_cases h : ∃ x : W, s(u, x) ∈ M
  · rw [dif_pos h, Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · intro huw; exact matching_unique_partner G hM h.choose_spec huw
  · rw [dif_neg h]
    constructor
    · intro hc; exact absurd hc (by simp)
    · intro huw; exact (h ⟨w, huw⟩).elim

private lemma matchPartner_eq_none_iff {W : Type*}
    (G : SimpleGraph W) {M : Finset (Sym2 W)} (hM : IsGraphMatching G M) (u : W) :
    matchPartner M u = none ↔ ¬ matchingSaturates M u := by
  rw [matching_mem_iff_exists_partner G hM u]
  unfold matchPartner
  by_cases h : ∃ w : W, s(u, w) ∈ M
  · rw [dif_pos h]; simp [h]
  · rw [dif_neg h]; simp [h]

private noncomputable def altSeq {W : Type*} (M₁ M₂ : Finset (Sym2 W)) (v₀ : W) : ℕ → Option W
  | 0 => some v₀
  | k + 1 => (altSeq M₁ M₂ v₀ k).bind (fun u => if Even k then matchPartner M₂ u else matchPartner M₁ u)

private lemma altSeq_step_some {W : Type*}
    (G : SimpleGraph W) {M₁ M₂ : Finset (Sym2 W)} (hM₁ : IsGraphMatching G M₁)
    (hM₂ : IsGraphMatching G M₂) (v₀ : W) {k : ℕ} {u w : W}
    (hk : altSeq M₁ M₂ v₀ k = some u) (hk1 : altSeq M₁ M₂ v₀ (k + 1) = some w) :
    if Even k then s(u, w) ∈ M₂ else s(u, w) ∈ M₁ := by
  simp only [altSeq, hk, Option.bind_some] at hk1
  split_ifs at hk1 ⊢ with h
  · exact (matchPartner_eq_some_iff G hM₂ u w).mp hk1
  · exact (matchPartner_eq_some_iff G hM₁ u w).mp hk1

private lemma altSeq_of_succ_some {W : Type*}
    (M₁ M₂ : Finset (Sym2 W)) (v₀ : W) {k : ℕ} {w : W}
    (hk1 : altSeq M₁ M₂ v₀ (k + 1) = some w) :
    ∃ u : W, altSeq M₁ M₂ v₀ k = some u := by
  cases h : altSeq M₁ M₂ v₀ k with
  | none => simp [altSeq, h] at hk1
  | some u => exact ⟨u, rfl⟩

private lemma altSeq_none_mono {W : Type*}
    (M₁ M₂ : Finset (Sym2 W)) (v₀ : W) {k m : ℕ}
    (hk : altSeq M₁ M₂ v₀ k = none) (hle : k ≤ m) :
    altSeq M₁ M₂ v₀ m = none := by
  induction m with
  | zero =>
    have : k = 0 := Nat.le_zero.mp hle
    exact this ▸ hk
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact hk
    · simp only [altSeq, ih (Nat.lt_succ_iff.mp hlt), Option.bind_none]

private lemma altSeq_inj {W : Type*}
    (G : SimpleGraph W) {M₁ M₂ : Finset (Sym2 W)} (hM₁ : IsGraphMatching G M₁)
    (hM₂ : IsGraphMatching G M₂) {v₀ : W} (hv₀ : ¬ matchingSaturates M₁ v₀) :
    ∀ {i j : ℕ} {x : W}, i < j → altSeq M₁ M₂ v₀ i = some x → altSeq M₁ M₂ v₀ j = some x → False := by
  have hpal : ∀ {a b : ℕ} {x : W}, a < b → (Even a ↔ ¬ Even b) →
      altSeq M₁ M₂ v₀ a = some x → altSeq M₁ M₂ v₀ b = some x → False := by
    intro a b x hab hpar ha hb
    have hrev : ∀ m : ℕ, a + m ≤ b - m →
        ∃ y : W, altSeq M₁ M₂ v₀ (a + m) = some y ∧ altSeq M₁ M₂ v₀ (b - m) = some y := by
      intro m
      induction m with
      | zero =>
        intro _; exact ⟨x, by simpa using ha, by simpa using hb⟩
      | succ m ih =>
        intro hle
        rcases ih (by omega) with ⟨y, ham, hbm⟩
        have hbm1_eq : b - m = (b - (m + 1)) + 1 := by omega
        rw [hbm1_eq] at hbm
        rcases altSeq_of_succ_some M₁ M₂ v₀ hbm with ⟨z, hz⟩
        have hstep_b := altSeq_step_some G hM₁ hM₂ v₀ hz hbm
        have hpar_eq : Even (a + m) ↔ Even (b - (m + 1)) := by
          rw [Nat.even_add]
          have hbe : Even (b - (m + 1)) ↔ (Even b ↔ Even (m + 1)) := by
            have : b = (b - (m + 1)) + (m + 1) := by omega
            have h1 := congrArg Even this
            rw [Nat.even_add] at h1
            tauto
          rw [hbe, Nat.even_add_one, hpar]
          tauto
        have ham1 : altSeq M₁ M₂ v₀ (a + (m + 1)) = some z := by
          rw [show a + (m + 1) = (a + m) + 1 by omega]
          simp only [altSeq, ham, Option.bind_some]
          by_cases he : Even (a + m)
          · rw [if_pos he]
            have he' : Even (b - (m + 1)) := hpar_eq.mp he
            rw [if_pos he'] at hstep_b
            exact (matchPartner_eq_some_iff G hM₂ y z).mpr (by rwa [Sym2.eq_swap])
          · rw [if_neg he]
            have he' : ¬ Even (b - (m + 1)) := fun h => he (hpar_eq.mpr h)
            rw [if_neg he'] at hstep_b
            exact (matchPartner_eq_some_iff G hM₁ y z).mpr (by rwa [Sym2.eq_swap])
        exact ⟨z, ham1, hz⟩
    have hodd_diff : Odd (b - a) := by
      have : b = a + (b - a) := by omega
      have h1 := congrArg Even this
      rw [Nat.even_add] at h1
      rw [← Nat.not_even_iff_odd]
      tauto
    rcases hodd_diff with ⟨t, ht⟩
    rcases hrev t (by omega) with ⟨y, h1, h2⟩
    have hstep_eq : b - t = (a + t) + 1 := by omega
    rw [hstep_eq] at h2
    have hloop := altSeq_step_some G hM₁ hM₂ v₀ h1 h2
    split_ifs at hloop
    · exact G.loopless.irrefl y (hM₂.1 _ hloop)
    · exact G.loopless.irrefl y (hM₁.1 _ hloop)
  intro i
  induction i with
  | zero =>
    intro j x h0j h0 hj
    simp only [altSeq, Option.some.injEq] at h0
    subst h0
    by_cases hje : Even j
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hj'odd : ¬ Even j' := by
        rw [Nat.even_add_one] at hje; exact hje
      rcases altSeq_of_succ_some M₁ M₂ v₀ hj with ⟨u, hu⟩
      have hstep := altSeq_step_some G hM₁ hM₂ v₀ hu hj
      rw [if_neg hj'odd] at hstep
      exact hv₀ ⟨s(u, v₀), hstep, Sym2.mem_mk_right _ _⟩
    · exact hpal h0j (by simp [hje]) rfl hj
  | succ i ih =>
    intro j x hij hi hj
    by_cases hpar : Even (i + 1) ↔ Even j
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hpar' : Even i ↔ Even j' := by
        rw [Nat.even_add_one, Nat.even_add_one] at hpar; tauto
      rcases altSeq_of_succ_some M₁ M₂ v₀ hi with ⟨u₁, hu₁⟩
      rcases altSeq_of_succ_some M₁ M₂ v₀ hj with ⟨u₂, hu₂⟩
      have hs₁ := altSeq_step_some G hM₁ hM₂ v₀ hu₁ hi
      have hs₂ := altSeq_step_some G hM₁ hM₂ v₀ hu₂ hj
      have hu_eq : u₁ = u₂ := by
        by_cases he : Even i
        · have he' : Even j' := hpar'.mp he
          rw [if_pos he] at hs₁; rw [if_pos he'] at hs₂
          exact matching_unique_partner G hM₂ (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
        · have he' : ¬ Even j' := fun h => he (hpar'.mpr h)
          rw [if_neg he] at hs₁; rw [if_neg he'] at hs₂
          exact matching_unique_partner G hM₁ (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
      exact ih (by omega) hu₁ (hu_eq ▸ hu₂)
    · exact hpal hij (by tauto) hi hj

/-- **Core Alternating-Path Exchange Lemma:**
Given matchings `M₁, M₂` of `G` and `v₀` unsaturated by `M₁`, either `M₁` can be augmented by 1,
or there exist a vertex `z` unsaturated by `M₂` and matchings `M₁', M₂'` of the same sizes as
`M₁, M₂` swapping the unsaturated endpoints `v₀ ↔ z`. -/
private lemma alternating_exchange {W : Type*} [Fintype W]
    (G : SimpleGraph W) {M₁ M₂ : Finset (Sym2 W)} (hM₁ : IsGraphMatching G M₁)
    (hM₂ : IsGraphMatching G M₂) {v₀ : W} (hv₀ : ¬ matchingSaturates M₁ v₀) :
    (∃ M₁' : Finset (Sym2 W), IsGraphMatching G M₁' ∧ M₁'.card = M₁.card + 1) ∨
    (∃ (z : W) (M₁' M₂' : Finset (Sym2 W)),
      IsGraphMatching G M₁' ∧ IsGraphMatching G M₂' ∧
      M₁'.card = M₁.card ∧ M₂'.card = M₂.card ∧
      ¬ matchingSaturates M₂ z ∧
      (∀ w : W, matchingSaturates M₁' w ↔ w ≠ z ∧ (w = v₀ ∨ matchingSaturates M₁ w)) ∧
      (∀ w : W, matchingSaturates M₂' w ↔ w ≠ v₀ ∧ (w = z ∨ matchingSaturates M₂ w))) := by
  have hex_none : ∃ k : ℕ, altSeq M₁ M₂ v₀ k = none := by
    by_contra hall
    push Not at hall
    let f : Fin (Fintype.card W + 1) → W := fun k =>
      (altSeq M₁ M₂ v₀ k.1).get (Option.isSome_iff_ne_none.mpr (hall k.1))
    have hf_some : ∀ k : Fin (Fintype.card W + 1), altSeq M₁ M₂ v₀ k.1 = some (f k) := by
      intro k; exact (Option.some_get (Option.isSome_iff_ne_none.mpr (hall k.1))).symm
    have hfinj : Function.Injective f := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact altSeq_inj G hM₁ hM₂ hv₀ hlt (hf_some a) (hab ▸ hf_some b)
      · exact altSeq_inj G hM₁ hM₂ hv₀ hgt (hf_some b) (hab.symm ▸ hf_some a)
    have hle := Fintype.card_le_of_injective f hfinj
    simp at hle
  let N := Nat.find hex_none
  have hN_none : altSeq M₁ M₂ v₀ N = none := Nat.find_spec hex_none
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0] at hN_none; simp [altSeq] at hN_none
  let L := N - 1
  have hL_succ : L + 1 = N := by omega
  have hle_some : ∀ k : ℕ, k ≤ L → altSeq M₁ M₂ v₀ k ≠ none := by
    intro k hk; exact Nat.find_min hex_none (by omega)
  let vert : ∀ k : ℕ, k ≤ L → W := fun k hk =>
    (altSeq M₁ M₂ v₀ k).get (Option.isSome_iff_ne_none.mpr (hle_some k hk))
  have hvert_some : ∀ (k : ℕ) (hk : k ≤ L), altSeq M₁ M₂ v₀ k = some (vert k hk) := by
    intro k hk; exact (Option.some_get (Option.isSome_iff_ne_none.mpr (hle_some k hk))).symm
  have hvert_eq : ∀ {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L), i = j → vert i hi = vert j hj := by
    rintro i _ hi hj rfl; rfl
  have hvert_zero : vert 0 (Nat.zero_le L) = v₀ := by
    have := hvert_some 0 (Nat.zero_le L)
    simp [altSeq] at this; exact this.symm
  have hvert_inj : ∀ {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L), vert i hi = vert j hj → i = j := by
    intro i j hi hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact altSeq_inj G hM₁ hM₂ hv₀ hlt (hvert_some i hi) (heq ▸ hvert_some j hj)
    · exact altSeq_inj G hM₁ hM₂ hv₀ hgt (hvert_some j hj) (heq.symm ▸ hvert_some i hi)
  let edgeAt : Fin L → Sym2 W := fun k =>
    s(vert k.1 (by omega), vert (k.1 + 1) (by omega))
  have hedgeAt_mem : ∀ k : Fin L,
      if Even k.1 then edgeAt k ∈ M₂ else edgeAt k ∈ M₁ := fun k =>
    altSeq_step_some G hM₁ hM₂ v₀ (hvert_some k.1 (by omega)) (hvert_some (k.1 + 1) (by omega))
  have hedgeAt_inj : Function.Injective edgeAt := by
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    rcases Sym2.eq_iff.mp hab with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (hvert_inj (by omega) (by omega) h1)
    · have ha1 := hvert_inj (by omega) (by omega) h1
      have ha2 := hvert_inj (by omega) (by omega) h2
      omega
  let E_even : Finset (Sym2 W) := (Finset.univ.filter (fun k : Fin L => Even k.1)).image edgeAt
  let E_odd : Finset (Sym2 W) := (Finset.univ.filter (fun k : Fin L => ¬ Even k.1)).image edgeAt
  have hE_even_sub : E_even ⊆ M₂ := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
    have h := hedgeAt_mem k
    rwa [if_pos (Finset.mem_filter.mp hk).2] at h
  have hE_odd_sub : E_odd ⊆ M₁ := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
    have h := hedgeAt_mem k
    rwa [if_neg (Finset.mem_filter.mp hk).2] at h
  -- Helper: which vertices appear in `E_even` and `E_odd`
  have hmem_E_even_iff : ∀ w : W, (∃ e ∈ E_even, w ∈ e) ↔
      ∃ (k : ℕ) (hk : k ≤ L), vert k hk = w ∧ (if Even k then k < L else 0 < k) := by
    intro w
    constructor
    · rintro ⟨e, he, hwe⟩
      rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
      have hke : Even k.1 := (Finset.mem_filter.mp hk).2
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact ⟨k.1, by omega, rfl, by rw [if_pos hke]; exact k.isLt⟩
      · exact ⟨k.1 + 1, by omega, rfl, by rw [if_neg (by rw [Nat.even_add_one]; exact not_not.mpr hke)]; omega⟩
    · rintro ⟨k, hk, rfl, hcond⟩
      by_cases hke : Even k
      · rw [if_pos hke] at hcond
        refine ⟨edgeAt ⟨k, hcond⟩, Finset.mem_image.mpr ⟨⟨k, hcond⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hke⟩, rfl⟩, Sym2.mem_mk_left _ _⟩
      · rw [if_neg hke] at hcond
        have hk1e : Even (k - 1) := by
          have : k = (k - 1) + 1 := by omega
          rw [this, Nat.even_add_one] at hke; exact not_not.mp hke
        refine ⟨edgeAt ⟨k - 1, by omega⟩, Finset.mem_image.mpr ⟨⟨k - 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1e⟩, rfl⟩, ?_⟩
        dsimp only [edgeAt]
        exact Sym2.mem_iff.mpr (Or.inr (hvert_eq hk (by omega) (show k = k - 1 + 1 by omega)))
  have hmem_E_odd_iff : ∀ w : W, (∃ e ∈ E_odd, w ∈ e) ↔
      ∃ (k : ℕ) (hk : k ≤ L), vert k hk = w ∧ (if Even k then 0 < k else k < L) := by
    intro w
    constructor
    · rintro ⟨e, he, hwe⟩
      rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
      have hko : ¬ Even k.1 := (Finset.mem_filter.mp hk).2
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact ⟨k.1, by omega, rfl, by rw [if_neg hko]; exact k.isLt⟩
      · exact ⟨k.1 + 1, by omega, rfl, by rw [if_pos (by rw [Nat.even_add_one]; exact hko)]; omega⟩
    · rintro ⟨k, hk, rfl, hcond⟩
      by_cases hke : Even k
      · rw [if_pos hke] at hcond
        have hk1o : ¬ Even (k - 1) := by
          have : k = (k - 1) + 1 := by omega
          rw [this, Nat.even_add_one] at hke; exact hke
        refine ⟨edgeAt ⟨k - 1, by omega⟩, Finset.mem_image.mpr ⟨⟨k - 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1o⟩, rfl⟩, ?_⟩
        dsimp only [edgeAt]
        exact Sym2.mem_iff.mpr (Or.inr (hvert_eq hk (by omega) (show k = k - 1 + 1 by omega)))
      · rw [if_neg hke] at hcond
        refine ⟨edgeAt ⟨k, hcond⟩, Finset.mem_image.mpr ⟨⟨k, hcond⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hke⟩, rfl⟩, Sym2.mem_mk_left _ _⟩
  -- For any `k ≤ L`, `M₁`-edges incident to `vert k` lie in `E_odd`!
  have hM1_vert : ∀ (k : ℕ) (hk : k ≤ L) (e : Sym2 W), e ∈ M₁ → vert k hk ∈ e → e ∈ E_odd := by
    intro k hk e heM1 hve
    by_cases hke : Even k
    · by_cases hk0 : k = 0
      · subst hk0
        rw [hvert_zero] at hve
        exact (hv₀ ⟨e, heM1, hve⟩).elim
      · have hko : ¬ Even (k - 1) := by
          have : k = (k - 1) + 1 := by omega
          rw [this, Nat.even_add_one] at hke; exact hke
        have he_path : edgeAt ⟨k - 1, by omega⟩ ∈ E_odd :=
          Finset.mem_image.mpr ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hko⟩, rfl⟩
        have hve_path : vert k hk ∈ edgeAt ⟨k - 1, by omega⟩ := by
          dsimp only [edgeAt]
          exact Sym2.mem_iff.mpr (Or.inr (hvert_eq hk (by omega) (show k = k - 1 + 1 by omega)))
        by_contra hne_mem
        have hne : e ≠ edgeAt ⟨k - 1, by omega⟩ := fun h => hne_mem (h ▸ he_path)
        exact hM₁.2 _ heM1 _ (hE_odd_sub he_path) hne (vert k hk) hve hve_path
    · by_cases hkL : k = L
      · subst hkL
        have hnone : altSeq M₁ M₂ v₀ (L + 1) = none := hL_succ ▸ hN_none
        simp only [altSeq, hvert_some L hk, Option.bind_some, if_neg hke] at hnone
        exact ((matchPartner_eq_none_iff G hM₁ (vert L hk)).mp hnone ⟨e, heM1, hve⟩).elim
      · have he_path : edgeAt ⟨k, by omega⟩ ∈ E_odd :=
          Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hke⟩, rfl⟩
        by_contra hne_mem
        have hne : e ≠ edgeAt ⟨k, by omega⟩ := fun h => hne_mem (h ▸ he_path)
        exact hM₁.2 _ heM1 _ (hE_odd_sub he_path) hne (vert k hk) hve (Sym2.mem_mk_left _ _)
  -- Similarly, for any `k ≤ L`, `M₂`-edges incident to `vert k` lie in `E_even`!
  have hM2_vert : ∀ (k : ℕ) (hk : k ≤ L) (e : Sym2 W), e ∈ M₂ → vert k hk ∈ e → e ∈ E_even := by
    intro k hk e heM2 hve
    by_cases hke : Even k
    · by_cases hkL : k = L
      · subst hkL
        have hnone : altSeq M₁ M₂ v₀ (L + 1) = none := hL_succ ▸ hN_none
        simp only [altSeq, hvert_some L hk, Option.bind_some, if_pos hke] at hnone
        exact ((matchPartner_eq_none_iff G hM₂ (vert L hk)).mp hnone ⟨e, heM2, hve⟩).elim
      · have he_path : edgeAt ⟨k, by omega⟩ ∈ E_even :=
          Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hke⟩, rfl⟩
        by_contra hne_mem
        have hne : e ≠ edgeAt ⟨k, by omega⟩ := fun h => hne_mem (h ▸ he_path)
        exact hM₂.2 _ heM2 _ (hE_even_sub he_path) hne (vert k hk) hve (Sym2.mem_mk_left _ _)
    · have hk0 : 0 < k := by
        by_contra h0; have : k = 0 := by omega
        subst this; exact hke (⟨0, rfl⟩ : Even 0)
      have hk1e : Even (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        rw [this, Nat.even_add_one] at hke; exact not_not.mp hke
      have he_path : edgeAt ⟨k - 1, by omega⟩ ∈ E_even :=
        Finset.mem_image.mpr ⟨⟨k - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1e⟩, rfl⟩
      have hve_path : vert k hk ∈ edgeAt ⟨k - 1, by omega⟩ := by
        dsimp only [edgeAt]
        exact Sym2.mem_iff.mpr (Or.inr (hvert_eq hk (by omega) (show k = k - 1 + 1 by omega)))
      by_contra hne_mem
      have hne : e ≠ edgeAt ⟨k - 1, by omega⟩ := fun h => hne_mem (h ▸ he_path)
      exact hM₂.2 _ heM2 _ (hE_even_sub he_path) hne (vert k hk) hve hve_path
  -- Define flipped matchings `M₁' = (M₁ \ E_odd) ∪ E_even` and `M₂' = (M₂ \ E_even) ∪ E_odd`
  let M₁' : Finset (Sym2 W) := (M₁ \ E_odd) ∪ E_even
  let M₂' : Finset (Sym2 W) := (M₂ \ E_even) ∪ E_odd
  have hdisj1 : Disjoint (M₁ \ E_odd) E_even := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he2 with ⟨k, _, rfl⟩
    exact (Finset.mem_sdiff.mp he1).2 (hM1_vert k.1 (by omega) _ (Finset.mem_sdiff.mp he1).1 (Sym2.mem_mk_left _ _))
  have hdisj2 : Disjoint (M₂ \ E_even) E_odd := by
    rw [Finset.disjoint_left]
    intro e he2 he1
    rcases Finset.mem_image.mp he1 with ⟨k, _, rfl⟩
    exact (Finset.mem_sdiff.mp he2).2 (hM2_vert k.1 (by omega) _ (Finset.mem_sdiff.mp he2).1 (Sym2.mem_mk_left _ _))
  have hM₁'_match : IsGraphMatching G M₁' := by
    refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ => ?_⟩
    · rcases Finset.mem_union.mp he with h | h
      · exact hM₁.1 e (Finset.mem_sdiff.mp h).1
      · exact hM₂.1 e (hE_even_sub h)
    · rcases Finset.mem_union.mp he₁ with h1 | h1 <;> rcases Finset.mem_union.mp he₂ with h2 | h2
      · exact hM₁.2 e₁ (Finset.mem_sdiff.mp h1).1 e₂ (Finset.mem_sdiff.mp h2).1 hne v hv₁ hv₂
      · rcases (hmem_E_even_iff v).mp ⟨e₂, h2, hv₂⟩ with ⟨k, hk, rfl, _⟩
        exact (Finset.mem_sdiff.mp h1).2 (hM1_vert k hk e₁ (Finset.mem_sdiff.mp h1).1 hv₁)
      · rcases (hmem_E_even_iff v).mp ⟨e₁, h1, hv₁⟩ with ⟨k, hk, rfl, _⟩
        exact (Finset.mem_sdiff.mp h2).2 (hM1_vert k hk e₂ (Finset.mem_sdiff.mp h2).1 hv₂)
      · exact hM₂.2 e₁ (hE_even_sub h1) e₂ (hE_even_sub h2) hne v hv₁ hv₂
  have hM₂'_match : IsGraphMatching G M₂' := by
    refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ => ?_⟩
    · rcases Finset.mem_union.mp he with h | h
      · exact hM₂.1 e (Finset.mem_sdiff.mp h).1
      · exact hM₁.1 e (hE_odd_sub h)
    · rcases Finset.mem_union.mp he₁ with h1 | h1 <;> rcases Finset.mem_union.mp he₂ with h2 | h2
      · exact hM₂.2 e₁ (Finset.mem_sdiff.mp h1).1 e₂ (Finset.mem_sdiff.mp h2).1 hne v hv₁ hv₂
      · rcases (hmem_E_odd_iff v).mp ⟨e₂, h2, hv₂⟩ with ⟨k, hk, rfl, _⟩
        exact (Finset.mem_sdiff.mp h1).2 (hM2_vert k hk e₁ (Finset.mem_sdiff.mp h1).1 hv₁)
      · rcases (hmem_E_odd_iff v).mp ⟨e₁, h1, hv₁⟩ with ⟨k, hk, rfl, _⟩
        exact (Finset.mem_sdiff.mp h2).2 (hM2_vert k hk e₂ (Finset.mem_sdiff.mp h2).1 hv₂)
      · exact hM₁.2 e₁ (hE_odd_sub h1) e₂ (hE_odd_sub h2) hne v hv₁ hv₂
  -- Count `E_even` and `E_odd`
  have hE_even_card : E_even.card = (Finset.univ.filter (fun k : Fin L => Even k.1)).card :=
    Finset.card_image_of_injective _ hedgeAt_inj
  have hE_odd_card : E_odd.card = (Finset.univ.filter (fun k : Fin L => ¬ Even k.1)).card :=
    Finset.card_image_of_injective _ hedgeAt_inj
  have hcard_even_odd : ∀ m : ℕ,
      (Finset.univ.filter (fun k : Fin m => Even k.1)).card = (m + 1) / 2 ∧
      (Finset.univ.filter (fun k : Fin m => ¬ Even k.1)).card = m / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hbi_e : (Finset.univ.filter (fun k : Fin (m + 1) => Even k.1)).card =
          (Finset.univ.filter (fun k : Fin m => Even k.1)).card + (if Even m then 1 else 0) := by
        let S0 := (Finset.univ.filter (fun k : Fin m => Even k.1)).image Fin.castSucc
        have hS0_card : S0.card = (Finset.univ.filter (fun k : Fin m => Even k.1)).card :=
          Finset.card_image_of_injective _ (Fin.castSucc_injective m)
        by_cases hm : Even m
        · rw [if_pos hm]
          have heq : Finset.univ.filter (fun k : Fin (m + 1) => Even k.1) =
              insert (Fin.last m) S0 := by
            ext x; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_image]
            constructor
            · intro hx
              by_cases hxm : x.1 = m
              · left; exact Fin.ext hxm
              · right; exact ⟨⟨x.1, by omega⟩, hx, Fin.ext rfl⟩
            · rintro (rfl | ⟨y, hy, rfl⟩)
              · exact hm
              · exact hy
          have hnot : Fin.last m ∉ S0 := by
            simp only [S0, Finset.mem_image, not_exists, not_and]
            intro y _ h; have := congrArg Fin.val h; simp at this; omega
          rw [heq, Finset.card_insert_of_notMem hnot, hS0_card]
        · rw [if_neg hm, add_zero]
          have heq : Finset.univ.filter (fun k : Fin (m + 1) => Even k.1) = S0 := by
            ext x; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hx
              have hxm : x.1 ≠ m := fun h => hm (h ▸ hx)
              exact ⟨⟨x.1, by omega⟩, hx, Fin.ext rfl⟩
            · rintro ⟨y, hy, rfl⟩; exact hy
          rw [heq, hS0_card]
      have hsum_m : (Finset.univ.filter (fun k : Fin (m + 1) => Even k.1)).card +
          (Finset.univ.filter (fun k : Fin (m + 1) => ¬ Even k.1)).card = m + 1 := by
        have hd : Disjoint (Finset.univ.filter (fun k : Fin (m + 1) => Even k.1))
            (Finset.univ.filter (fun k : Fin (m + 1) => ¬ Even k.1)) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hu : Finset.univ.filter (fun k : Fin (m + 1) => Even k.1) ∪
            Finset.univ.filter (fun k : Fin (m + 1) => ¬ Even k.1) = Finset.univ := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact em _
        rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
      rcases ih with ⟨he_m, _⟩
      by_cases hm : Even m
      · rcases hm with ⟨r, rfl⟩
        rw [if_pos ⟨r, rfl⟩, he_m] at hbi_e; omega
      · rw [if_neg hm, he_m] at hbi_e
        obtain ⟨r, hr⟩ : Odd m := Nat.not_even_iff_odd.mp hm
        omega
  have hEe : E_even.card = (L + 1) / 2 := hE_even_card.trans (hcard_even_odd L).1
  have hEo : E_odd.card = L / 2 := hE_odd_card.trans (hcard_even_odd L).2
  have hM1'_card : M₁'.card = M₁.card - E_odd.card + E_even.card := by
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_sdiff_of_subset hE_odd_sub]
  have hM2'_card : M₂'.card = M₂.card - E_even.card + E_odd.card := by
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_sdiff_of_subset hE_even_sub]
  have hEo_le : E_odd.card ≤ M₁.card := Finset.card_le_card hE_odd_sub
  have hEe_le : E_even.card ≤ M₂.card := Finset.card_le_card hE_even_sub
  by_cases hLe : Even L
  · right
    let z := vert L le_rfl
    have hz_unmat : ¬ matchingSaturates M₂ z := by
      have hnone : altSeq M₁ M₂ v₀ (L + 1) = none := hL_succ ▸ hN_none
      simp only [altSeq, hvert_some L le_rfl, Option.bind_some, if_pos hLe] at hnone
      exact (matchPartner_eq_none_iff G hM₂ z).mp hnone
    have hcard1 : M₁'.card = M₁.card := by
      rcases hLe with ⟨r, hr⟩; omega
    have hcard2 : M₂'.card = M₂.card := by
      rcases hLe with ⟨r, hr⟩; omega
    refine ⟨z, M₁', M₂', hM₁'_match, hM₂'_match, hcard1, hcard2, hz_unmat, ?_, ?_⟩
    · intro w
      constructor
      · rintro ⟨e, he, hwe⟩
        rcases Finset.mem_union.mp he with h1 | h2
        · have heM1 := (Finset.mem_sdiff.mp h1).1
          have hnot_path : ∀ (k : ℕ) (hk : k ≤ L), vert k hk ≠ w := by
            intro k hk hkw
            exact (Finset.mem_sdiff.mp h1).2 (hM1_vert k hk e heM1 (hkw ▸ hwe))
          exact ⟨fun hwz => hnot_path L le_rfl hwz.symm, Or.inr ⟨e, heM1, hwe⟩⟩
        · rcases (hmem_E_even_iff w).mp ⟨e, h2, hwe⟩ with ⟨k, hk, rfl, hcond⟩
          have hne_z : vert k hk ≠ z := by
            intro heq
            have hkL : k = L := hvert_inj hk le_rfl heq
            subst hkL; rw [if_pos hLe] at hcond; exact lt_irrefl _ hcond
          refine ⟨hne_z, ?_⟩
          by_cases hk0 : k = 0
          · left; subst hk0; exact hvert_zero
          · right
            have hcond' : if Even k then 0 < k else k < L := by
              by_cases hke : Even k
              · rw [if_pos hke]; omega
              · rw [if_neg hke]
                have : k ≠ L := fun h => hke (h ▸ hLe)
                omega
            rcases (hmem_E_odd_iff (vert k hk)).mpr ⟨k, hk, rfl, hcond'⟩ with ⟨e', he', hwe'⟩
            exact ⟨e', hE_odd_sub he', hwe'⟩
      · rintro ⟨hwz, hww | ⟨e, heM1, hwe⟩⟩
        · rw [hww] at hwz ⊢
          have hLpos : 0 < L := by
            by_contra h0; have hL0 : L = 0 := by omega
            apply hwz; dsimp only [z]
            exact hvert_zero.symm.trans (hvert_eq (Nat.zero_le L) le_rfl hL0.symm)
          rcases (hmem_E_even_iff v₀).mpr ⟨0, Nat.zero_le L, hvert_zero, by simp [hLpos]⟩ with ⟨e, he, hwe⟩
          exact ⟨e, Finset.mem_union_right _ he, hwe⟩
        · by_cases heO : e ∈ E_odd
          · rcases (hmem_E_odd_iff w).mp ⟨e, heO, hwe⟩ with ⟨k, hk, rfl, hcond⟩
            have hkL : k < L := by
              have : k ≠ L := fun h => hwz (by subst h; rfl)
              omega
            have hcond' : if Even k then k < L else 0 < k := by
              by_cases hke : Even k
              · rw [if_pos hke]; exact hkL
              · rw [if_neg hke]
                have : k ≠ 0 := fun h => hke (h ▸ (⟨0, rfl⟩ : Even 0))
                omega
            rcases (hmem_E_even_iff (vert k hk)).mpr ⟨k, hk, rfl, hcond'⟩ with ⟨e', he', hwe'⟩
            exact ⟨e', Finset.mem_union_right _ he', hwe'⟩
          · exact ⟨e, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨heM1, heO⟩), hwe⟩
    · intro w
      constructor
      · rintro ⟨e, he, hwe⟩
        rcases Finset.mem_union.mp he with h1 | h2
        · have heM2 := (Finset.mem_sdiff.mp h1).1
          have hnot_path : ∀ (k : ℕ) (hk : k ≤ L), vert k hk ≠ w := by
            intro k hk hkw
            exact (Finset.mem_sdiff.mp h1).2 (hM2_vert k hk e heM2 (hkw ▸ hwe))
          exact ⟨fun hw0 => hnot_path 0 (Nat.zero_le L) (hvert_zero.trans hw0.symm), Or.inr ⟨e, heM2, hwe⟩⟩
        · rcases (hmem_E_odd_iff w).mp ⟨e, h2, hwe⟩ with ⟨k, hk, rfl, hcond⟩
          have hne_0 : vert k hk ≠ v₀ := by
            intro heq
            have hk0 : k = 0 := hvert_inj hk (Nat.zero_le L) (heq.trans hvert_zero.symm)
            subst hk0; simp at hcond
          refine ⟨hne_0, ?_⟩
          by_cases hkL : k = L
          · left; subst hkL; rfl
          · right
            have hcond' : if Even k then k < L else 0 < k := by
              by_cases hke : Even k
              · rw [if_pos hke]; omega
              · rw [if_neg hke]
                have : k ≠ 0 := fun h => hke (h ▸ (⟨0, rfl⟩ : Even 0))
                omega
            rcases (hmem_E_even_iff (vert k hk)).mpr ⟨k, hk, rfl, hcond'⟩ with ⟨e', he', hwe'⟩
            exact ⟨e', hE_even_sub he', hwe'⟩
      · rintro ⟨hw0, rfl | ⟨e, heM2, hwe⟩⟩
        · have hLpos : 0 < L := by
            by_contra h0; have hL0 : L = 0 := by omega
            apply hw0; dsimp only [z]
            exact (hvert_eq (Nat.zero_le L) le_rfl hL0.symm).symm.trans hvert_zero
          rcases (hmem_E_odd_iff z).mpr ⟨L, le_rfl, rfl, by rw [if_pos hLe]; exact hLpos⟩ with ⟨e, he, hwe⟩
          exact ⟨e, Finset.mem_union_right _ he, hwe⟩
        · by_cases heE : e ∈ E_even
          · rcases (hmem_E_even_iff w).mp ⟨e, heE, hwe⟩ with ⟨k, hk, rfl, hcond⟩
            have hk0 : 0 < k := by
              have : k ≠ 0 := fun h => hw0 (by subst h; exact hvert_zero)
              omega
            have hcond' : if Even k then 0 < k else k < L := by
              by_cases hke : Even k
              · rw [if_pos hke]; exact hk0
              · rw [if_neg hke]
                have : k ≠ L := fun h => hke (h ▸ hLe)
                omega
            rcases (hmem_E_odd_iff (vert k hk)).mpr ⟨k, hk, rfl, hcond'⟩ with ⟨e', he', hwe'⟩
            exact ⟨e', Finset.mem_union_right _ he', hwe'⟩
          · exact ⟨e, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨heM2, heE⟩), hwe⟩
  · left
    obtain ⟨r, hr⟩ : Odd L := Nat.not_even_iff_odd.mp hLe
    exact ⟨M₁', hM₁'_match, by omega⟩

/-! ### Private Helpers: Connected Components & Tutte–Berge Upper Bound -/

private lemma sum_comp_ncard_eq_card {W : Type*} [Fintype W] (F : SimpleGraph W) :
    ∑ c : F.ConnectedComponent, c.supp.ncard = Fintype.card W := by
  have hbi : (Finset.univ : Finset W) =
      (Finset.univ : Finset F.ConnectedComponent).biUnion
        (fun c => Finset.univ.filter (fun v : W => v ∈ c.supp)) := by
    ext v; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨F.connectedComponentMk v, rfl⟩
  have hcard := congrArg Finset.card hbi
  rw [Finset.card_univ] at hcard
  rw [Finset.card_biUnion (fun c₁ _ c₂ _ hne => by
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2))] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Set.ncard_coe_finset]; refine congrArg Set.ncard ?_; ext v; simp

/-- Every odd component `c` of `G - S` has at least one vertex that is either unmatched in `M`
or matched by `M` to a vertex of `S`. -/
private lemma odd_comp_has_escape {W : Type*} [Fintype W]
    (G : SimpleGraph W) (S : Finset W) {M : Finset (Sym2 W)} (hM : IsGraphMatching G M)
    (c : (G.induce {v : W | v ∉ S}).ConnectedComponent) (hodd : Odd c.supp.ncard) :
    ∃ v : {x : W | x ∉ S}, v ∈ c.supp ∧
      (¬ matchingSaturates M v.1 ∨ ∃ s ∈ S, s(v.1, s) ∈ M) := by
  by_contra hno
  push Not at hno
  let Vc : Finset W := (Finset.univ.filter (fun v : {x : W | x ∉ S} => v ∈ c.supp)).image Subtype.val
  have hVc_card : Vc.card = c.supp.ncard := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, ← Set.ncard_coe_finset]
    refine congrArg Set.ncard ?_; ext v; simp
  let Mc : Finset (Sym2 W) := M.filter (fun e => ∀ w ∈ e, w ∈ Vc)
  have hVc_bi : Vc = Mc.biUnion (fun e => Finset.univ.filter (fun w : W => w ∈ e)) := by
    ext w
    simp only [Mc, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw
      rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      have hvc : v ∈ c.supp := (Finset.mem_filter.mp hv).2
      have hsat : matchingSaturates M v.1 := (hno v hvc).1
      rcases (matching_mem_iff_exists_partner G hM v.1).mp hsat with ⟨u, hvuM⟩
      have huS : u ∉ S := fun huS => (hno v hvc).2 u huS hvuM
      have huv_adj : (G.induce {x : W | x ∉ S}).Adj v ⟨u, huS⟩ := hM.1 _ hvuM
      have huc : (⟨u, huS⟩ : {x : W | x ∉ S}) ∈ c.supp := by
        have h1 : (G.induce {x : W | x ∉ S}).connectedComponentMk v = c := hvc
        rw [← h1]
        exact SimpleGraph.ConnectedComponent.sound huv_adj.symm.reachable
      have huVc : u ∈ Vc :=
        Finset.mem_image.mpr ⟨⟨u, huS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huc⟩, rfl⟩
      refine ⟨s(v.1, u), ⟨hvuM, fun z hz => ?_⟩, Sym2.mem_mk_left _ _⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact hw
      · exact huVc
    · rintro ⟨e, ⟨_, hall⟩, hwe⟩
      exact hall w hwe
  have hVc_even : Even Vc.card := by
    rw [hVc_bi]
    rw [Finset.card_biUnion (fun e₁ he₁ e₂ he₂ hne => by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      exact hM.2 e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 hne w
        (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2)]
    have h2 : ∀ e ∈ Mc, (Finset.univ.filter (fun w : W => w ∈ e)).card = 2 := by
      intro e he
      have hedge := hM.1 e (Finset.mem_filter.mp he).1
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := fun h => G.loopless.irrefl a (h ▸ hedge)
        have hflt : Finset.univ.filter (fun w : W => w ∈ s(a, b)) = {a, b} := by
          ext w; simp [Sym2.mem_iff]
        rw [hflt, Finset.card_pair hab]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    exact even_two_mul _
  rw [hVc_card] at hVc_even
  exact (Nat.not_even_iff_odd.mpr hodd) hVc_even

/-- Accounting lemma underlying Tutte–Berge and `maximum_matching_gallai_edmonds`:
for any matching `M` and `S : Finset W`, letting `Esc(c)` be the vertices of component `c` of
`G - S` that are unmatched in `M` or matched to `S`, we have:
1. `∑ c, |Esc(c)| ≤ (unmatched in W) + |S|`,
2. `2 * M.card + odd(G - S) ≤ |W| + |S|`,
3. When equality `2 * M.card + odd(G - S) = |W| + |S|` holds, every `s ∈ S` is matched to
   a vertex outside `S`, every odd component of `G - S` has `|Esc(c)| = 1`, and every even
   component of `G - S` has `|Esc(c)| = 0`. -/
private lemma tutte_berge_accounting {W : Type*} [Fintype W]
    (G : SimpleGraph W) (S : Finset W) {M : Finset (Sym2 W)} (hM : IsGraphMatching G M) :
    let F := G.induce {v : W | v ∉ S}
    let Esc : F.ConnectedComponent → Finset {v : W | v ∉ S} := fun c =>
      Finset.univ.filter (fun v => v ∈ c.supp ∧ (¬ matchingSaturates M v.1 ∨ ∃ s ∈ S, s(v.1, s) ∈ M))
    2 * M.card + oddComponentsCount F ≤ Fintype.card W + S.card ∧
    (2 * M.card + oddComponentsCount F = Fintype.card W + S.card →
      (∀ s ∈ S, ∃ v : W, v ∉ S ∧ s(s, v) ∈ M) ∧
      (∀ c : F.ConnectedComponent, Odd c.supp.ncard → (Esc c).card = 1) ∧
      (∀ c : F.ConnectedComponent, ¬ Odd c.supp.ncard → (Esc c).card = 0)) := by
  intro F Esc
  let UnsatAll : Finset W := Finset.univ.filter (fun v : W => ¬ matchingSaturates M v)
  let UnsatOut : Finset W := Finset.univ.filter (fun v : W => v ∉ S ∧ ¬ matchingSaturates M v)
  let ToS : Finset W := Finset.univ.filter (fun v : W => v ∉ S ∧ ∃ s ∈ S, s(v, s) ∈ M)
  let FromS : Finset W := S.filter (fun s => ∃ v : W, v ∉ S ∧ s(s, v) ∈ M)
  have hUnsat_card : 2 * M.card + UnsatAll.card = Fintype.card W := by
    have hd : Disjoint (Finset.univ.filter (fun v : W => matchingSaturates M v)) UnsatAll := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu : Finset.univ.filter (fun v : W => matchingSaturates M v) ∪ UnsatAll = Finset.univ := by
      ext v; simp [UnsatAll, em]
    have hc := Finset.card_union_of_disjoint hd
    rw [hu, Finset.card_univ, card_saturated_eq_two_mul G hM] at hc
    exact hc.symm
  have hToS_eq_FromS : ToS.card = FromS.card := by
    refine Finset.card_bij (fun v hv => (Finset.mem_filter.mp hv).2.2.choose) ?_ ?_ ?_
    · intro v hv
      have h1 := (Finset.mem_filter.mp hv).2
      have hs := h1.2.choose_spec
      exact Finset.mem_filter.mpr ⟨hs.1, v, h1.1, by rw [Sym2.eq_swap]; exact hs.2⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have hs₁ := (Finset.mem_filter.mp hv₁).2.2.choose_spec.2
      have hs₂ := (Finset.mem_filter.mp hv₂).2.2.choose_spec.2
      rw [← heq] at hs₂
      exact matching_unique_partner G hM (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
    · intro s hs
      rcases (Finset.mem_filter.mp hs).2 with ⟨v, hvS, hsv⟩
      have hvToS : v ∈ ToS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS, s,
        (Finset.mem_filter.mp hs).1, by rwa [Sym2.eq_swap]⟩
      refine ⟨v, hvToS, ?_⟩
      have hs' := (Finset.mem_filter.mp hvToS).2.2.choose_spec.2
      exact matching_unique_partner G hM hs' (by rwa [Sym2.eq_swap])
  have hDisj_UT : Disjoint UnsatOut ToS := by
    rw [Finset.disjoint_left]; intro v h1 h2
    rcases (Finset.mem_filter.mp h2).2.2 with ⟨s, _, hvs⟩
    exact (Finset.mem_filter.mp h1).2.2 ⟨s(v, s), hvs, Sym2.mem_mk_left _ _⟩
  have hsum_Esc : ∑ c : F.ConnectedComponent, (Esc c).card = UnsatOut.card + ToS.card := by
    rw [← Finset.card_union_of_disjoint hDisj_UT]
    have hbi : (Finset.univ : Finset F.ConnectedComponent).biUnion Esc =
        Finset.univ.filter (fun v : {x : W | x ∉ S} =>
          ¬ matchingSaturates M v.1 ∨ ∃ s ∈ S, s(v.1, s) ∈ M) := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Esc, Finset.mem_filter]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨F.connectedComponentMk v, rfl, h⟩⟩
    have hcard_bi : (Finset.univ.biUnion Esc).card = ∑ c : F.ConnectedComponent, (Esc c).card :=
      Finset.card_biUnion (fun c₁ _ c₂ _ hne => by
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro v h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1))
    rw [← hcard_bi, hbi]
    refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
    · intro v hv
      rcases (Finset.mem_filter.mp hv).2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2, h⟩)
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro w hw
      rcases Finset.mem_union.mp hw with h | h
      · have h' := (Finset.mem_filter.mp h).2
        exact ⟨⟨w, h'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h'.2⟩, rfl⟩
      · have h' := (Finset.mem_filter.mp h).2
        exact ⟨⟨w, h'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h'.2⟩, rfl⟩
  let OddC : Finset F.ConnectedComponent := Finset.univ.filter (fun c => Odd c.supp.ncard)
  let EvenC : Finset F.ConnectedComponent := Finset.univ.filter (fun c => ¬ Odd c.supp.ncard)
  have hOddC_card : OddC.card = oddComponentsCount F := by
    unfold oddComponentsCount; rw [← Set.ncard_coe_finset]; refine congrArg Set.ncard ?_; ext c; simp [OddC]
  have hEsc_ge_one : ∀ c ∈ OddC, 1 ≤ (Esc c).card := by
    intro c hc
    obtain ⟨v, hvc, hve⟩ := odd_comp_has_escape G S hM c (Finset.mem_filter.mp hc).2
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc, hve⟩⟩
  have hsplit_sum : ∑ c : F.ConnectedComponent, (Esc c).card =
      (∑ c ∈ OddC, (Esc c).card) + (∑ c ∈ EvenC, (Esc c).card) := by
    have hd : Disjoint OddC EvenC := by
      rw [Finset.disjoint_left]; intro c h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu : OddC ∪ EvenC = Finset.univ := by
      ext c; simp only [OddC, EvenC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _
    rw [← Finset.sum_union hd, hu]
  have hOdd_le : OddC.card ≤ ∑ c ∈ OddC, (Esc c).card := by
    simpa using Finset.sum_le_sum hEsc_ge_one
  have hUnsatOut_le : UnsatOut.card ≤ UnsatAll.card :=
    Finset.card_le_card (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.2⟩)
  have hFromS_le : FromS.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hmain_le : 2 * M.card + oddComponentsCount F ≤ Fintype.card W + S.card := by omega
  refine ⟨hmain_le, fun heq => ?_⟩
  have hFromS_eq : FromS.card = S.card := by omega
  have hOdd_eq : ∑ c ∈ OddC, (Esc c).card = OddC.card := by omega
  have hEven_eq : ∑ c ∈ EvenC, (Esc c).card = 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    have hsub : FromS = S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hFromS_eq.symm)
    rw [← hsub] at hs
    exact (Finset.mem_filter.mp hs).2
  · intro c hodd
    have hcOdd : c ∈ OddC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩
    by_contra hne1
    have hge2 : 2 ≤ (Esc c).card := by have := hEsc_ge_one c hcOdd; omega
    have hgt : OddC.card < ∑ c' ∈ OddC, (Esc c').card := by
      have := Finset.sum_lt_sum (s := OddC) (f := fun _ => (1 : ℕ)) (g := fun c' => (Esc c').card)
        hEsc_ge_one ⟨c, hcOdd, by omega⟩
      simpa using this
    omega
  · intro c heven
    have hcEven : c ∈ EvenC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heven⟩
    exact Finset.sum_eq_zero_iff.mp hEven_eq c hcEven

/-! ### Core Graph Theory: Factor-Criticality of Connected All-Exposable Graphs -/

private lemma connected_all_exposable_factorCritical {W : Type*} [Fintype W] [Nonempty W]
    (G : SimpleGraph W) (hconn : G.Connected) (hall : ∀ v : W, v ∈ geExposable G) :
    Odd (Fintype.card W) ∧ IsFactorCritical G ∧ 2 * maxMatchingSize G + 1 = Fintype.card W := by
  -- Every maximum matching misses at most one vertex!
  have hat_most_one : ∀ M : Finset (Sym2 W), IsMaximumMatching G M →
      ∀ u v : W, ¬ matchingSaturates M u → ¬ matchingSaturates M v → u = v := by
    by_contra hbad
    push Not at hbad
    have hex_n : ∃ n : ℕ, ∃ (M : Finset (Sym2 W)) (u v : W) (p : G.Walk u v),
        IsMaximumMatching G M ∧ u ≠ v ∧ ¬ matchingSaturates M u ∧ ¬ matchingSaturates M v ∧
        p.length = n := by
      rcases hbad with ⟨M, hM, u, v, hu, hv, huv⟩
      rcases hconn u v with ⟨p⟩
      exact ⟨p.length, M, u, v, p, hM, huv, hu, hv, rfl⟩
    let n := Nat.find hex_n
    rcases Nat.find_spec hex_n with ⟨M, u, v, p, hM, huv, hu, hv, hp⟩
    change p.length = n at hp
    have hn_ne0 : n ≠ 0 := by
      intro h0; rw [h0] at hp
      cases p with
      | nil => exact huv rfl
      | cons _ _ => simp at hp
    have hn_ne1 : n ≠ 1 := by
      intro h1; rw [h1] at hp
      cases p with
      | nil => simp at hp
      | cons hadj p' =>
        cases p' with
        | nil =>
          have hnot_mem : s(u, v) ∉ M := fun h => hu ⟨s(u, v), h, Sym2.mem_mk_left _ _⟩
          have hM1 : IsGraphMatching G (insert s(u, v) M) := by
            refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne x hx₁ hx₂ => ?_⟩
            · rcases Finset.mem_insert.mp he with rfl | h
              · exact hadj
              · exact hM.1.1 e h
            · rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
              rcases Finset.mem_insert.mp he₂ with rfl | h2
              · exact (hne rfl).elim
              · rcases Sym2.mem_iff.mp hx₁ with rfl | rfl
                · exact hu ⟨e₂, h2, hx₂⟩
                · exact hv ⟨e₂, h2, hx₂⟩
              · rcases Sym2.mem_iff.mp hx₂ with rfl | rfl
                · exact hu ⟨e₁, h1, hx₁⟩
                · exact hv ⟨e₁, h1, hx₁⟩
              · exact hM.1.2 e₁ h1 e₂ h2 hne x hx₁ hx₂
          have hle := hM.2 _ hM1
          rw [Finset.card_insert_of_notMem hnot_mem] at hle
          omega
        | cons _ _ => simp at hp
    have hn_ge2 : 2 ≤ n := by omega
    cases p with
    | nil => simp at hp; omega
    | cons hadj p' =>
      rename_i w
      have hwu : w ≠ u := fun h => G.loopless.irrefl u (h ▸ hadj)
      have hwv : w ≠ v := by
        intro h; subst h
        have hnot_mem : s(u, w) ∉ M := fun hm => hu ⟨s(u, w), hm, Sym2.mem_mk_left _ _⟩
        have hM1 : IsGraphMatching G (insert s(u, w) M) := by
          refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne x hx₁ hx₂ => ?_⟩
          · rcases Finset.mem_insert.mp he with rfl | hm
            · exact hadj
            · exact hM.1.1 e hm
          · rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
            rcases Finset.mem_insert.mp he₂ with rfl | h2
            · exact (hne rfl).elim
            · rcases Sym2.mem_iff.mp hx₁ with rfl | rfl
              · exact hu ⟨e₂, h2, hx₂⟩
              · exact hv ⟨e₂, h2, hx₂⟩
            · rcases Sym2.mem_iff.mp hx₂ with rfl | rfl
              · exact hu ⟨e₁, h1, hx₁⟩
              · exact hv ⟨e₁, h1, hx₁⟩
            · exact hM.1.2 e₁ h1 e₂ h2 hne x hx₁ hx₂
        have hle := hM.2 _ hM1
        rw [Finset.card_insert_of_notMem hnot_mem] at hle; omega
      rcases hall w with ⟨Mw, hMw, hw_un⟩
      rcases alternating_exchange G hMw.1 hM.1 hw_un with ⟨M1', hM1', hcard1⟩ |
        ⟨z, _, M2', _, hM2', _, hcard2, _, _, hsat2⟩
      · have := hMw.2 M1' hM1'; omega
      · have hM2'_max : IsMaximumMatching G M2' := by
          rw [isMaximumMatching_iff_card] at hM ⊢
          exact ⟨hM2', hcard2.trans hM.2⟩
        have hw_un2 : ¬ matchingSaturates M2' w := fun h => ((hsat2 w).mp h).1 rfl
        by_cases hzu : z = u
        · have hzv : z ≠ v := fun h => huv (hzu.symm.trans h)
          have hv_un2 : ¬ matchingSaturates M2' v := fun h => by
            rcases ((hsat2 v).mp h).2 with rfl | hsat
            · exact hzv rfl
            · exact hv hsat
          have hlt : p'.length < n := by simp at hp; omega
          exact Nat.find_min hex_n hlt ⟨M2', w, v, p', hM2'_max, hwv, hw_un2, hv_un2, rfl⟩
        · have hu_un2 : ¬ matchingSaturates M2' u := fun h => by
            rcases ((hsat2 u).mp h).2 with h' | hsat
            · exact hzu h'.symm
            · exact hu hsat
          have h1lt : 1 < n := by omega
          exact Nat.find_min hex_n h1lt
            ⟨M2', u, w, SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil,
             hM2'_max, hwu.symm, hu_un2, hw_un2, rfl⟩
  have hfc : IsFactorCritical G := by
    intro w
    rcases hall w with ⟨Mw, hMw, hw_un⟩
    let W' : Set W := {x : W | x ≠ w}
    let valW' : W' → W := Subtype.val
    let Mw' : Finset (Sym2 W') :=
      Finset.univ.filter (fun e => e.map valW' ∈ Mw)
    refine ⟨Mw', ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne x hx₁ hx₂ => ?_⟩, fun x => ?_⟩
    · have hm := hMw.1.1 _ (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with | _ a b => exact hm
    · have hne' : e₁.map valW' ≠ e₂.map valW' :=
        fun h => hne (Sym2.map.injective Subtype.val_injective h)
      exact hMw.1.2 _ (Finset.mem_filter.mp he₁).2 _ (Finset.mem_filter.mp he₂).2 hne' (valW' x)
        (Sym2.mem_map.mpr ⟨x, hx₁, rfl⟩) (Sym2.mem_map.mpr ⟨x, hx₂, rfl⟩)
    · have hxsat : matchingSaturates Mw (valW' x) := by
        by_contra hxu
        exact x.2 (hat_most_one Mw hMw (valW' x) w hxu hw_un)
      rcases (matching_mem_iff_exists_partner G hMw.1 (valW' x)).mp hxsat with ⟨y, hxy⟩
      have hyw : y ≠ w := fun h => hw_un ⟨s(valW' x, y), hxy, h ▸ Sym2.mem_mk_right _ _⟩
      let y' : W' := ⟨y, hyw⟩
      have hmap_eq : (s(x, y') : Sym2 W').map valW' = s(valW' x, y) := rfl
      refine ⟨s(x, y'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap_eq.symm ▸ hxy⟩,
        Sym2.mem_mk_left _ _⟩
  obtain ⟨w0⟩ := ‹Nonempty W›
  rcases hall w0 with ⟨M0, hM0, hw0_un⟩
  have hM0_card : M0.card = maxMatchingSize G := ((isMaximumMatching_iff_card G).mp hM0).2
  have hsat_flt : Finset.univ.filter (fun v : W => matchingSaturates M0 v) = Finset.univ.erase w0 := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun hs hvw => hw0_un (hvw ▸ hs), fun hne => by
      by_contra hu; exact hne (hat_most_one M0 hM0 v w0 hu hw0_un)⟩
  have h2 := card_saturated_eq_two_mul G hM0.1
  rw [hsat_flt, Finset.card_erase_of_mem (Finset.mem_univ w0), Finset.card_univ] at h2
  have hpos : 1 ≤ Fintype.card W := Fintype.card_pos
  have heq : 2 * maxMatchingSize G + 1 = Fintype.card W := by omega
  exact ⟨⟨maxMatchingSize G, by omega⟩, hfc, heq⟩

/-! ### Core Graph Theory: Lovász Inductive Proof of Gallai–Edmonds -/

private lemma gallai_edmonds_core_aux :
    ∀ (n : ℕ) {W : Type*} [Fintype W] (G : SimpleGraph W), Fintype.card W = n →
    let E := geExposable G
    let A := geNeighbors G
    let R := geRemainder G
    (∀ c : (G.induce E).ConnectedComponent,
      Odd c.supp.ncard ∧ IsFactorCritical ((G.induce E).induce c.supp)) ∧
    HasPerfectMatching (G.induce R) ∧
    2 * maxMatchingSize G + oddComponentsCount (G.induce E) = Fintype.card W + A.ncard := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ G hcard E A R
    by_cases hAne : A.Nonempty
    · -- Inductive step: delete `a ∈ A`!
      rcases hAne with ⟨a, haA⟩
      have ha_notE : a ∉ E := haA.1
      rcases haA.2 with ⟨e0, he0E, hae0⟩
      let Wa := ({v : W | v ≠ a} : Set W)
      let Ga := G.induce Wa
      have hcard_a : Fintype.card Wa = n - 1 := by
        have h1 : Fintype.card Wa = Fintype.card W - 1 := by convert card_subtype_ne a
        omega
      have hlt_n : n - 1 < n := by
        have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨a⟩
        omega
      -- Helper: lifting matchings between `Ga` and `G`
      have hlift : ∀ {Ma : Finset (Sym2 Wa)}, IsGraphMatching Ga Ma →
          IsGraphMatching G (Ma.image (Sym2.map Subtype.val)) ∧
          (Ma.image (Sym2.map Subtype.val)).card = Ma.card ∧
          ¬ matchingSaturates (Ma.image (Sym2.map Subtype.val)) a ∧
          (∀ w : Wa, matchingSaturates (Ma.image (Sym2.map Subtype.val)) w.1 ↔ matchingSaturates Ma w) := by
        intro Ma hMa
        have hinj : Function.Injective (Sym2.map (Subtype.val : Wa → W)) :=
          Sym2.map.injective Subtype.val_injective
        refine ⟨⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne x hx₁ hx₂ => ?_⟩,
          Finset.card_image_of_injective _ hinj, ?_, ?_⟩
        · rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
          have hedge := hMa.1 e' he'
          induction e' using Sym2.ind with | _ u v => exact hedge
        · rcases Finset.mem_image.mp he₁ with ⟨e₁', he₁', rfl⟩
          rcases Finset.mem_image.mp he₂ with ⟨e₂', he₂', rfl⟩
          have hne' : e₁' ≠ e₂' := fun h => hne (congrArg _ h)
          rcases Sym2.mem_map.mp hx₁ with ⟨x₁, hx₁', rfl⟩
          rcases Sym2.mem_map.mp hx₂ with ⟨x₂, hx₂', hx_eq⟩
          have hx12 : x₁ = x₂ := Subtype.ext hx_eq.symm
          exact hMa.2 e₁' he₁' e₂' he₂' hne' x₁ hx₁' (hx12 ▸ hx₂')
        · rintro ⟨e, he, hae⟩
          rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
          rcases Sym2.mem_map.mp hae with ⟨x, _, hxa⟩
          exact x.2 hxa
        · intro w
          constructor
          · rintro ⟨e, he, hwe⟩
            rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
            rcases Sym2.mem_map.mp hwe with ⟨x, hx, hxw⟩
            have : x = w := Subtype.ext hxw
            exact ⟨e', he', this ▸ hx⟩
          · rintro ⟨e', he', hwe'⟩
            exact ⟨e'.map Subtype.val, Finset.mem_image_of_mem _ he', Sym2.mem_map.mpr ⟨w, hwe', rfl⟩⟩
      have hdrop : ∀ {M : Finset (Sym2 W)}, IsMaximumMatching G M →
          ∃ Ma : Finset (Sym2 Wa), IsGraphMatching Ga Ma ∧ Ma.card = M.card - 1 ∧
            (∀ w : Wa, ¬ matchingSaturates M w.1 → ¬ matchingSaturates Ma w) := by
        intro M hM
        have ha_sat : matchingSaturates M a := by
          by_contra hu; exact ha_notE ⟨M, hM, hu⟩
        rcases (matching_mem_iff_exists_partner G hM.1 a).mp ha_sat with ⟨b, hab⟩
        let Ma : Finset (Sym2 Wa) := Finset.univ.filter (fun e => e.map Subtype.val ∈ M)
        have hMa_match : IsGraphMatching Ga Ma := by
          refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne x hx₁ hx₂ => ?_⟩
          · have hm := hM.1.1 _ (Finset.mem_filter.mp he).2
            induction e using Sym2.ind with | _ u v => exact hm
          · have hne' : e₁.map Subtype.val ≠ e₂.map Subtype.val :=
              fun h => hne (Sym2.map.injective Subtype.val_injective h)
            exact hM.1.2 _ (Finset.mem_filter.mp he₁).2 _ (Finset.mem_filter.mp he₂).2 hne' x.1
              (Sym2.mem_map.mpr ⟨x, hx₁, rfl⟩) (Sym2.mem_map.mpr ⟨x, hx₂, rfl⟩)
        have hMa_img : Ma.image (Sym2.map Subtype.val) = M.erase s(a, b) := by
          ext e
          simp only [Ma, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          constructor
          · rintro ⟨e', he', rfl⟩
            refine ⟨fun heq => ?_, he'⟩
            have ha_in : a ∈ e'.map Subtype.val := heq ▸ Sym2.mem_mk_left a b
            rcases Sym2.mem_map.mp ha_in with ⟨x, _, hxa⟩
            exact x.2 hxa
          · rintro ⟨hne, heM⟩
            induction e using Sym2.ind with
            | _ u v =>
              have hu : u ≠ a := fun h => by
                subst h; exact hM.1.2 _ heM _ hab hne u (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
              have hv : v ≠ a := fun h => by
                subst h; exact hM.1.2 _ heM _ hab hne v (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
              exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), heM, rfl⟩
        have hMa_card : Ma.card = M.card - 1 := by
          have hinj : Function.Injective (Sym2.map (Subtype.val : Wa → W)) :=
            Sym2.map.injective Subtype.val_injective
          rw [← Finset.card_image_of_injective Ma hinj, hMa_img, Finset.card_erase_of_mem hab]
        refine ⟨Ma, hMa_match, hMa_card, fun w hwu ⟨e', he', hwe'⟩ => ?_⟩
        exact hwu ⟨e'.map Subtype.val, (Finset.mem_filter.mp he').2, Sym2.mem_map.mpr ⟨w, hwe', rfl⟩⟩
      -- Prove `maxMatchingSize Ga = maxMatchingSize G - 1` and `1 ≤ maxMatchingSize G`
      have hnu_pos : 1 ≤ maxMatchingSize G := by
        obtain ⟨M, hM, hMc⟩ := exists_isMaximumMatching G
        have ha_sat : matchingSaturates M a := by
          by_contra hu; exact ha_notE ⟨M, hM, hu⟩
        rcases ha_sat with ⟨e, he, _⟩
        have := Finset.card_pos.mpr ⟨e, he⟩; omega
      have hnu_eq : maxMatchingSize Ga = maxMatchingSize G - 1 := by
        obtain ⟨M, hM, hMc⟩ := exists_isMaximumMatching G
        obtain ⟨Ma, hMa, hMac, _⟩ := hdrop hM
        obtain ⟨Ma_max, hMa_max, hMa_max_c⟩ := exists_isMaximumMatching Ga
        have hge : maxMatchingSize G - 1 ≤ maxMatchingSize Ga := by
          have := hMa_max.2 Ma hMa; omega
        have hle : maxMatchingSize Ga ≤ maxMatchingSize G - 1 := by
          obtain ⟨hL_m, hL_c, hL_a, _⟩ := hlift hMa_max.1
          have h1 : Ma_max.card ≤ M.card := hL_c ▸ hM.2 _ hL_m
          by_contra hgt
          have heq : Ma_max.card = M.card := by omega
          have hL_max : IsMaximumMatching G (Ma_max.image (Sym2.map Subtype.val)) := by
            rw [isMaximumMatching_iff_card]; exact ⟨hL_m, by omega⟩
          exact ha_notE ⟨_, hL_max, hL_a⟩
        omega
      -- Prove `geExposable Ga = {w : Wa | w.1 ∈ E}`!
      have hEa_eq : ∀ w : Wa, w ∈ geExposable Ga ↔ w.1 ∈ E := by
        intro w
        constructor
        · rintro ⟨Ma, hMa, hwu⟩
          by_cases hwe0 : w.1 = e0
          · exact hwe0.symm ▸ he0E
          have hMa_c : Ma.card = maxMatchingSize G - 1 := by
            have := ((isMaximumMatching_iff_card Ga).mp hMa).2; omega
          obtain ⟨hL_m, hL_c, hL_a, hL_sat⟩ := hlift hMa.1
          let M1 := Ma.image (Sym2.map Subtype.val)
          have hM1_w : ¬ matchingSaturates M1 w.1 := fun h => hwu ((hL_sat w).mp h)
          rcases he0E with ⟨M2, hM2, he0_un⟩
          have hM2_c : M2.card = maxMatchingSize G := ((isMaximumMatching_iff_card G).mp hM2).2
          -- Apply `alternating_exchange` starting at `e0` (unmatched in `M2`) between `M2` and `M1`!
          rcases alternating_exchange G hM2.1 hL_m he0_un with ⟨M2', hM2', h2c⟩ |
            ⟨z, M2', M1', hM2', hM1', h2c, h1c, hz_un1, hsat2, hsat1⟩
          · have := hM2.2 M2' hM2'; omega
          · have hM2'_max : IsMaximumMatching G M2' := by
              rw [isMaximumMatching_iff_card]; exact ⟨hM2', by omega⟩
            have hz_un2' : ¬ matchingSaturates M2' z := fun h => ((hsat2 z).mp h).1 rfl
            by_cases hzw : z = w.1
            · exact ⟨M2', hM2'_max, hzw ▸ hz_un2'⟩
            · by_cases hza : z = a
              · exact (ha_notE ⟨M2', hM2'_max, hza ▸ hz_un2'⟩).elim
              · -- `z ≠ w.1` and `z ≠ a`, so `M1'` misses `w.1`, `a`, and `e0`!
                have hw_un1' : ¬ matchingSaturates M1' w.1 := fun h => by
                  rcases ((hsat1 w.1).mp h).2 with rfl | hsat
                  · exact hzw rfl
                  · exact hM1_w hsat
                have ha_un1' : ¬ matchingSaturates M1' a := fun h => by
                  rcases ((hsat1 a).mp h).2 with rfl | hsat
                  · exact hza rfl
                  · exact hL_a hsat
                have he0_un1' : ¬ matchingSaturates M1' e0 := fun h => ((hsat1 e0).mp h).1 rfl
                have hnot_mem : s(a, e0) ∉ M1' := fun hm => ha_un1' ⟨s(a, e0), hm, Sym2.mem_mk_left _ _⟩
                have hMadd : IsGraphMatching G (insert s(a, e0) M1') := by
                  refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne x hx₁ hx₂ => ?_⟩
                  · rcases Finset.mem_insert.mp he with rfl | hm
                    · exact hae0
                    · exact hM1'.1 e hm
                  · rcases Finset.mem_insert.mp he₁ with rfl | h1 <;>
                    rcases Finset.mem_insert.mp he₂ with rfl | h2
                    · exact (hne rfl).elim
                    · rcases Sym2.mem_iff.mp hx₁ with rfl | rfl
                      · exact ha_un1' ⟨e₂, h2, hx₂⟩
                      · exact he0_un1' ⟨e₂, h2, hx₂⟩
                    · rcases Sym2.mem_iff.mp hx₂ with rfl | rfl
                      · exact ha_un1' ⟨e₁, h1, hx₁⟩
                      · exact he0_un1' ⟨e₁, h1, hx₁⟩
                    · exact hM1'.2 e₁ h1 e₂ h2 hne x hx₁ hx₂
                have hMadd_max : IsMaximumMatching G (insert s(a, e0) M1') := by
                  rw [isMaximumMatching_iff_card]
                  refine ⟨hMadd, ?_⟩
                  rw [Finset.card_insert_of_notMem hnot_mem]; omega
                have hw_un_add : ¬ matchingSaturates (insert s(a, e0) M1') w.1 := by
                  rintro ⟨e, he, hwe⟩
                  rcases Finset.mem_insert.mp he with rfl | hm
                  · rcases Sym2.mem_iff.mp hwe with h | h
                    · exact w.2 h
                    · exact hwe0 h
                  · exact hw_un1' ⟨e, hm, hwe⟩
                exact ⟨insert s(a, e0) M1', hMadd_max, hw_un_add⟩
        · rintro ⟨M, hM, hwu⟩
          obtain ⟨Ma, hMa, hMac, hdrop_un⟩ := hdrop hM
          have hMc : M.card = maxMatchingSize G := ((isMaximumMatching_iff_card G).mp hM).2
          have hMa_max : IsMaximumMatching Ga Ma := by
            rw [isMaximumMatching_iff_card]; exact ⟨hMa, by omega⟩
          exact ⟨Ma, hMa_max, hdrop_un w hwu⟩
      -- Note: handle `w.1 = e0` cleanly right at the start of `hEa_eq`!
      -- Wait: let's lift `Aa` and `Ra` too!
      have hAa_eq : ∀ w : Wa, w ∈ geNeighbors Ga ↔ w.1 ∈ A := by
        intro w
        simp only [geNeighbors, Set.mem_setOf_eq, A]
        constructor
        · rintro ⟨hwE, e, heEa, hwe⟩
          exact ⟨fun h => hwE ((hEa_eq w).mpr h), e.1, (hEa_eq e).mp heEa, hwe⟩
        · rintro ⟨hwE, e, heE, hwe⟩
          have hea : e ≠ a := fun h => ha_notE (h ▸ heE)
          exact ⟨fun h => hwE ((hEa_eq w).mp h), ⟨e, hea⟩, (hEa_eq ⟨e, hea⟩).mpr heE, hwe⟩
      have hRa_eq : ∀ w : Wa, w ∈ geRemainder Ga ↔ w.1 ∈ R := by
        intro w
        change (w ∉ geExposable Ga ∧ w ∉ geNeighbors Ga) ↔ (w.1 ∉ E ∧ w.1 ∉ A)
        rw [hEa_eq w, hAa_eq w]
      -- Apply IH to `Ga`!
      obtain ⟨hIH_fc, hIH_R, hIH_tb⟩ := ih (n - 1) hlt_n Ga hcard_a
      -- Graph isomorphisms `G[E] ≃g Ga[Ea]` and `G[R] ≃g Ga[Ra]`!
      let isoE : (G.induce E) ≃g (Ga.induce (geExposable Ga)) :=
        { toFun := fun x => ⟨⟨x.1, fun h => ha_notE (h ▸ x.2)⟩, (hEa_eq _).mpr x.2⟩
          invFun := fun x => ⟨x.1.1, (hEa_eq x.1).mp x.2⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          map_rel_iff' := Iff.rfl }
      let isoR : (G.induce R) ≃g (Ga.induce (geRemainder Ga)) :=
        { toFun := fun x => ⟨⟨x.1, fun h => x.2.2 (h ▸ haA)⟩, (hRa_eq _).mpr x.2⟩
          invFun := fun x => ⟨x.1.1, (hRa_eq x.1).mp x.2⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          map_rel_iff' := Iff.rfl }
      -- Transfer component oddness, factor-criticality, `HasPerfectMatching`, and `oddComponentsCount`
      refine ⟨?_, ?_, ?_⟩
      · intro c
        let c' := c.map isoE.toHom
        have hsupp_bij : ∀ x : {v : W // v ∈ E}, x ∈ c.supp ↔ isoE x ∈ c'.supp := by
          intro x
          change (G.induce E).connectedComponentMk x = c ↔
            (Ga.induce (geExposable Ga)).connectedComponentMk (isoE x) = c.map isoE.toHom
          constructor
          · rintro rfl; rfl
          · intro h
            obtain ⟨u, rfl⟩ := c.exists_rep
            have := congrArg (SimpleGraph.ConnectedComponent.map isoE.symm.toHom) h
            change (G.induce E).connectedComponentMk (isoE.symm (isoE x)) =
              (G.induce E).connectedComponentMk (isoE.symm (isoE u)) at this
            rw [isoE.symm_apply_apply, isoE.symm_apply_apply] at this
            exact this
        have hncard_eq : c.supp.ncard = c'.supp.ncard := by
          rw [← card_subtype_eq_ncard, ← card_subtype_eq_ncard]
          exact Fintype.card_congr
            { toFun := fun x => ⟨isoE x.1, (hsupp_bij x.1).mp x.2⟩
              invFun := fun y => ⟨isoE.symm y.1, (hsupp_bij _).mpr (by simpa using y.2)⟩
              left_inv := fun _ => Subtype.ext (isoE.left_inv _)
              right_inv := fun _ => Subtype.ext (isoE.right_inv _) }
        refine ⟨hncard_eq ▸ (hIH_fc c').1, fun w => ?_⟩
        rcases (hIH_fc c').2 ⟨isoE w.1, (hsupp_bij w.1).mp w.2⟩ with ⟨M', hM'⟩
        let φ : {x : {v : {u : W // u ∈ E} // v ∈ c.supp} | x ≠ w} ≃
            {x : {v : {u : Wa // u ∈ geExposable Ga} // v ∈ c'.supp} |
              x ≠ ⟨isoE w.1, (hsupp_bij w.1).mp w.2⟩} :=
          { toFun := fun x => ⟨⟨isoE x.1.1, (hsupp_bij x.1.1).mp x.1.2⟩,
              fun h => x.2 (Subtype.ext (isoE.injective (congrArg Subtype.val h)))⟩
            invFun := fun y => ⟨⟨isoE.symm y.1.1, (hsupp_bij _).mpr (by simpa using y.1.2)⟩,
              fun h => y.2 (Subtype.ext (by
                have := congrArg (fun z => isoE z.1) h; simpa using this))⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext (isoE.left_inv _))
            right_inv := fun _ => Subtype.ext (Subtype.ext (isoE.right_inv _)) }
        refine ⟨M'.image (Sym2.map φ.symm), ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ => ?_⟩, fun v => ?_⟩
        · rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
          have hedge := hM'.1.1 e' he'
          induction e' using Sym2.ind with | _ u₁ u₂ => exact hedge
        · rcases Finset.mem_image.mp he₁ with ⟨e₁', he₁', rfl⟩
          rcases Finset.mem_image.mp he₂ with ⟨e₂', he₂', rfl⟩
          have hne' : e₁' ≠ e₂' := fun h => hne (congrArg _ h)
          rcases Sym2.mem_map.mp hv₁ with ⟨x₁, hx₁, hx1v⟩
          rcases Sym2.mem_map.mp hv₂ with ⟨x₂, hx₂, hx2v⟩
          have hx12 : x₁ = x₂ := φ.symm.injective (hx1v.trans hx2v.symm)
          exact hM'.1.2 e₁' he₁' e₂' he₂' hne' x₁ hx₁ (hx12 ▸ hx₂)
        · rcases hM'.2 (φ v) with ⟨e', he', hve'⟩
          exact ⟨e'.map φ.symm, Finset.mem_image_of_mem _ he',
            Sym2.mem_map.mpr ⟨φ v, hve', φ.left_inv v⟩⟩
      · rcases hIH_R with ⟨MR', hMR'⟩
        refine ⟨MR'.image (Sym2.map isoR.symm), ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ => ?_⟩, fun v => ?_⟩
        · rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
          have hedge := hMR'.1.1 e' he'
          induction e' using Sym2.ind with | _ u₁ u₂ => exact hedge
        · rcases Finset.mem_image.mp he₁ with ⟨e₁', he₁', rfl⟩
          rcases Finset.mem_image.mp he₂ with ⟨e₂', he₂', rfl⟩
          have hne' : e₁' ≠ e₂' := fun h => hne (congrArg _ h)
          rcases Sym2.mem_map.mp hv₁ with ⟨x₁, hx₁, hx1v⟩
          rcases Sym2.mem_map.mp hv₂ with ⟨x₂, hx₂, hx2v⟩
          have hx12 : x₁ = x₂ := isoR.symm.injective (hx1v.trans hx2v.symm)
          exact hMR'.1.2 e₁' he₁' e₂' he₂' hne' x₁ hx₁ (hx12 ▸ hx₂)
        · rcases hMR'.2 (isoR v) with ⟨e', he', hve'⟩
          exact ⟨e'.map isoR.symm, Finset.mem_image_of_mem _ he',
            Sym2.mem_map.mpr ⟨isoR v, hve', isoR.left_inv v⟩⟩
      · -- `oddComponentsCount (G.induce E) = oddComponentsCount (Ga.induce (geExposable Ga))`
        have hodd_eq : oddComponentsCount (G.induce E) = oddComponentsCount (Ga.induce (geExposable Ga)) := by
          let fC : (G.induce E).ConnectedComponent ≃ (Ga.induce (geExposable Ga)).ConnectedComponent :=
            { toFun := SimpleGraph.ConnectedComponent.map isoE.toHom
              invFun := SimpleGraph.ConnectedComponent.map isoE.symm.toHom
              left_inv := fun c => by
                obtain ⟨u, rfl⟩ := c.exists_rep
                change (G.induce E).connectedComponentMk (isoE.symm (isoE u)) = (G.induce E).connectedComponentMk u
                rw [isoE.symm_apply_apply]
              right_inv := fun c => by
                obtain ⟨u, rfl⟩ := c.exists_rep
                change (Ga.induce (geExposable Ga)).connectedComponentMk (isoE (isoE.symm u)) =
                  (Ga.induce (geExposable Ga)).connectedComponentMk u
                rw [isoE.apply_symm_apply] }
          have hnc_eq : ∀ c : (G.induce E).ConnectedComponent, c.supp.ncard = (fC c).supp.ncard := by
            intro c
            rw [← card_subtype_eq_ncard, ← card_subtype_eq_ncard]
            have hbij : ∀ x : {v : W // v ∈ E}, x ∈ c.supp ↔ isoE x ∈ (fC c).supp := by
              intro x
              change (G.induce E).connectedComponentMk x = c ↔
                (Ga.induce (geExposable Ga)).connectedComponentMk (isoE x) = fC c
              constructor
              · rintro rfl; rfl
              · intro h
                have := congrArg fC.symm h
                simpa [fC, SimpleGraph.ConnectedComponent.map_mk, isoE.left_inv] using this
            exact Fintype.card_congr
              { toFun := fun x => ⟨isoE x.1, (hbij x.1).mp x.2⟩
                invFun := fun y => ⟨isoE.symm y.1, (hbij _).mpr (by simpa using y.2)⟩
                left_inv := fun _ => Subtype.ext (isoE.left_inv _)
                right_inv := fun _ => Subtype.ext (isoE.right_inv _) }
          unfold oddComponentsCount
          rw [← card_subtype_eq_ncard, ← card_subtype_eq_ncard]
          convert Fintype.card_congr
            { toFun := fun c : {c : (G.induce E).ConnectedComponent | Odd c.supp.ncard} =>
                ⟨fC c.1, by show Odd (fC c.1).supp.ncard; rw [← hnc_eq c.1]; exact c.2⟩
              invFun := fun c : {c : (Ga.induce (geExposable Ga)).ConnectedComponent | Odd c.supp.ncard} =>
                ⟨fC.symm c.1, by
                  show Odd (fC.symm c.1).supp.ncard
                  have h := hnc_eq (fC.symm c.1); rw [fC.apply_symm_apply] at h; rw [h]; exact c.2⟩
              left_inv := fun c => Subtype.ext (fC.symm_apply_apply c.1)
              right_inv := fun c => Subtype.ext (fC.apply_symm_apply c.1) }
        have hA_ncard : (geNeighbors Ga).ncard + 1 = A.ncard := by
          rw [← card_subtype_eq_ncard, ← card_subtype_eq_ncard]
          have h1 : Fintype.card (geNeighbors Ga) =
              Fintype.card {x : {v : W // v ∈ A} // x ≠ ⟨a, haA⟩} :=
            Fintype.card_congr
              { toFun := fun x => ⟨⟨x.1.1, (hAa_eq x.1).mp x.2⟩, fun h => x.1.2 (congrArg Subtype.val h)⟩
                invFun := fun y => ⟨⟨y.1.1, fun h => y.2 (Subtype.ext h)⟩, (hAa_eq _).mpr y.1.2⟩
                left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
                right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
          have h2 : Fintype.card {x : {v : W // v ∈ A} // x ≠ ⟨a, haA⟩} =
              Fintype.card A - 1 := by
            convert card_subtype_ne (⟨a, haA⟩ : A)
          have hposA : 1 ≤ Fintype.card A := Fintype.card_pos_iff.mpr ⟨⟨a, haA⟩⟩
          omega
        have hW_pos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨a⟩
        rw [hnu_eq, ← hodd_eq, hcard_a] at hIH_tb
        omega
    · -- Base case: `A = ∅`! Then `G` splits as `G[E] ⊔ G[R]`!
      have hA_empty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hAne
      have hnoER : ∀ e ∈ E, ∀ r ∈ R, ¬ G.Adj e r := by
        intro e he r hr hadj
        exact hr.2 ⟨hr.1, e, he, hadj.symm⟩
      have hE_closed : ∀ u v : W, u ∈ E → G.Adj u v → v ∈ E := by
        intro u v hu hadj
        by_contra hv
        have : v ∈ A := ⟨hv, u, hu, hadj.symm⟩
        rw [hA_empty] at this; exact this
      -- Any matching `M` of `G` splits into `M_E` on `G[E]` and `M_R` on `G[R]` (and vice versa)!
      have hsplit_M : ∀ (M : Finset (Sym2 W)), IsGraphMatching G M →
          ∃ (ME : Finset (Sym2 {v : W // v ∈ E})) (MR : Finset (Sym2 {v : W // v ∈ R})),
            IsGraphMatching (G.induce E) ME ∧ IsGraphMatching (G.induce R) MR ∧
            ME.card + MR.card = M.card ∧
            (∀ x : {v : W // v ∈ E}, matchingSaturates ME x ↔ matchingSaturates M x.1) ∧
            (∀ x : {v : W // v ∈ R}, matchingSaturates MR x ↔ matchingSaturates M x.1) := by
        intro M hM
        let ME : Finset (Sym2 {v : W // v ∈ E}) := Finset.univ.filter (fun e => e.map Subtype.val ∈ M)
        let MR : Finset (Sym2 {v : W // v ∈ R}) := Finset.univ.filter (fun e => e.map Subtype.val ∈ M)
        have hME_m : IsGraphMatching (G.induce E) ME := by
          refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne x hx₁ hx₂ => ?_⟩
          · have hm := hM.1 _ (Finset.mem_filter.mp he).2
            induction e using Sym2.ind with | _ u v => exact hm
          · have hne' : e₁.map Subtype.val ≠ e₂.map Subtype.val :=
              fun h => hne (Sym2.map.injective Subtype.val_injective h)
            exact hM.2 _ (Finset.mem_filter.mp he₁).2 _ (Finset.mem_filter.mp he₂).2 hne' x.1
              (Sym2.mem_map.mpr ⟨x, hx₁, rfl⟩) (Sym2.mem_map.mpr ⟨x, hx₂, rfl⟩)
        have hMR_m : IsGraphMatching (G.induce R) MR := by
          refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne x hx₁ hx₂ => ?_⟩
          · have hm := hM.1 _ (Finset.mem_filter.mp he).2
            induction e using Sym2.ind with | _ u v => exact hm
          · have hne' : e₁.map Subtype.val ≠ e₂.map Subtype.val :=
              fun h => hne (Sym2.map.injective Subtype.val_injective h)
            exact hM.2 _ (Finset.mem_filter.mp he₁).2 _ (Finset.mem_filter.mp he₂).2 hne' x.1
              (Sym2.mem_map.mpr ⟨x, hx₁, rfl⟩) (Sym2.mem_map.mpr ⟨x, hx₂, rfl⟩)
        have hpart_edge : ∀ e ∈ M, (∃ e' ∈ ME, e'.map Subtype.val = e) ∨ (∃ e' ∈ MR, e'.map Subtype.val = e) := by
          intro e he
          have hedge := hM.1 e he
          induction e using Sym2.ind with
          | _ u v =>
            by_cases hu : u ∈ E
            · have hv : v ∈ E := hE_closed u v hu hedge
              exact Or.inl ⟨s(⟨u, hu⟩, ⟨v, hv⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
            · have hv : v ∉ E := fun h => hu (hE_closed v u h hedge.symm)
              have huR : u ∈ R := ⟨hu, by change u ∉ A; rw [hA_empty]; exact id⟩
              have hvR : v ∈ R := ⟨hv, by change v ∉ A; rw [hA_empty]; exact id⟩
              exact Or.inr ⟨s(⟨u, huR⟩, ⟨v, hvR⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
        have hcard_sum : ME.card + MR.card = M.card := by
          let IE := ME.image (Sym2.map (Subtype.val : {v : W // v ∈ E} → W))
          let IR := MR.image (Sym2.map (Subtype.val : {v : W // v ∈ R} → W))
          have hIE_c : IE.card = ME.card := Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
          have hIR_c : IR.card = MR.card := Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
          have hdisj : Disjoint IE IR := by
            rw [Finset.disjoint_left]; intro e h1 h2
            rcases Finset.mem_image.mp h1 with ⟨e1, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨e2, _, heq⟩
            induction e1 using Sym2.ind with
            | _ u _ =>
              have hu_in : u.1 ∈ e2.map Subtype.val := heq ▸ Sym2.mem_mk_left _ _
              rcases Sym2.mem_map.mp hu_in with ⟨r, _, hru⟩
              exact r.2.1 (hru.symm ▸ u.2)
          have hunion : IE ∪ IR = M := by
            ext e; simp only [IE, IR, Finset.mem_union, Finset.mem_image]
            constructor
            · rintro (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩)
              · exact (Finset.mem_filter.mp he').2
              · exact (Finset.mem_filter.mp he').2
            · exact hpart_edge e
          rw [← hIE_c, ← hIR_c, ← Finset.card_union_of_disjoint hdisj, hunion]
        refine ⟨ME, MR, hME_m, hMR_m, hcard_sum, ?_, ?_⟩
        · intro x
          constructor
          · rintro ⟨e, he, hxe⟩
            exact ⟨e.map Subtype.val, (Finset.mem_filter.mp he).2, Sym2.mem_map.mpr ⟨x, hxe, rfl⟩⟩
          · rintro ⟨e, heM, hxe⟩
            rcases hpart_edge e heM with ⟨e', he', rfl⟩ | ⟨e', _, rfl⟩
            · rcases Sym2.mem_map.mp hxe with ⟨y, hy, hyx⟩
              exact ⟨e', he', (Subtype.ext hyx) ▸ hy⟩
            · rcases Sym2.mem_map.mp hxe with ⟨r, _, hrx⟩
              exact (r.2.1 (hrx.symm ▸ x.2)).elim
        · intro x
          constructor
          · rintro ⟨e, he, hxe⟩
            exact ⟨e.map Subtype.val, (Finset.mem_filter.mp he).2, Sym2.mem_map.mpr ⟨x, hxe, rfl⟩⟩
          · rintro ⟨e, heM, hxe⟩
            rcases hpart_edge e heM with ⟨e', _, rfl⟩ | ⟨e', he', rfl⟩
            · rcases Sym2.mem_map.mp hxe with ⟨u, _, hux⟩
              exact (x.2.1 (hux ▸ u.2)).elim
            · rcases Sym2.mem_map.mp hxe with ⟨y, hy, hyx⟩
              exact ⟨e', he', (Subtype.ext hyx) ▸ hy⟩
      have hmerge_M : ∀ (ME : Finset (Sym2 {v : W // v ∈ E})) (MR : Finset (Sym2 {v : W // v ∈ R})),
          IsGraphMatching (G.induce E) ME → IsGraphMatching (G.induce R) MR →
          ∃ M : Finset (Sym2 W), IsGraphMatching G M ∧ M.card = ME.card + MR.card ∧
            (∀ x : {v : W // v ∈ E}, matchingSaturates M x.1 ↔ matchingSaturates ME x) ∧
            (∀ x : {v : W // v ∈ R}, matchingSaturates M x.1 ↔ matchingSaturates MR x) := by
        intro ME MR hME hMR
        let IE := ME.image (Sym2.map (Subtype.val : {v : W // v ∈ E} → W))
        let IR := MR.image (Sym2.map (Subtype.val : {v : W // v ∈ R} → W))
        have hIE_c : IE.card = ME.card := Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
        have hIR_c : IR.card = MR.card := Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
        have hdisj : Disjoint IE IR := by
          rw [Finset.disjoint_left]; intro e h1 h2
          rcases Finset.mem_image.mp h1 with ⟨e1, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨e2, _, heq⟩
          induction e1 using Sym2.ind with
          | _ u _ =>
            have hu_in : u.1 ∈ e2.map Subtype.val := heq ▸ Sym2.mem_mk_left _ _
            rcases Sym2.mem_map.mp hu_in with ⟨r, _, hru⟩
            exact r.2.1 (hru.symm ▸ u.2)
        refine ⟨IE ∪ IR, ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ => ?_⟩,
          by rw [Finset.card_union_of_disjoint hdisj, hIE_c, hIR_c], ?_, ?_⟩
        · rcases Finset.mem_union.mp he with h | h
          · rcases Finset.mem_image.mp h with ⟨e', he', rfl⟩
            have hm := hME.1 e' he'; induction e' using Sym2.ind with | _ a b => exact hm
          · rcases Finset.mem_image.mp h with ⟨e', he', rfl⟩
            have hm := hMR.1 e' he'; induction e' using Sym2.ind with | _ a b => exact hm
        · rcases Finset.mem_union.mp he₁ with h1 | h1 <;> rcases Finset.mem_union.mp he₂ with h2 | h2
          · rcases Finset.mem_image.mp h1 with ⟨e₁', he₁', rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨e₂', he₂', rfl⟩
            rcases Sym2.mem_map.mp hv₁ with ⟨x₁, hx₁, rfl⟩
            rcases Sym2.mem_map.mp hv₂ with ⟨x₂, hx₂, hx_eq⟩
            exact hME.2 e₁' he₁' e₂' he₂' (fun h => hne (congrArg _ h)) x₁ hx₁ ((Subtype.ext hx_eq.symm) ▸ hx₂)
          · rcases Finset.mem_image.mp h1 with ⟨e₁', _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨e₂', _, rfl⟩
            rcases Sym2.mem_map.mp hv₁ with ⟨x₁, _, rfl⟩
            rcases Sym2.mem_map.mp hv₂ with ⟨x₂, _, hx_eq⟩
            exact x₂.2.1 (hx_eq ▸ x₁.2)
          · rcases Finset.mem_image.mp h1 with ⟨e₁', _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨e₂', _, rfl⟩
            rcases Sym2.mem_map.mp hv₁ with ⟨x₁, _, rfl⟩
            rcases Sym2.mem_map.mp hv₂ with ⟨x₂, _, hx_eq⟩
            exact x₁.2.1 (hx_eq.symm ▸ x₂.2)
          · rcases Finset.mem_image.mp h1 with ⟨e₁', he₁', rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨e₂', he₂', rfl⟩
            rcases Sym2.mem_map.mp hv₁ with ⟨x₁, hx₁, rfl⟩
            rcases Sym2.mem_map.mp hv₂ with ⟨x₂, hx₂, hx_eq⟩
            exact hMR.2 e₁' he₁' e₂' he₂' (fun h => hne (congrArg _ h)) x₁ hx₁ ((Subtype.ext hx_eq.symm) ▸ hx₂)
        · intro x
          constructor
          · rintro ⟨e, he, hxe⟩
            rcases Finset.mem_union.mp he with h | h
            · rcases Finset.mem_image.mp h with ⟨e', he', rfl⟩
              rcases Sym2.mem_map.mp hxe with ⟨y, hy, hyx⟩
              exact ⟨e', he', (Subtype.ext hyx) ▸ hy⟩
            · rcases Finset.mem_image.mp h with ⟨e', _, rfl⟩
              rcases Sym2.mem_map.mp hxe with ⟨r, _, hrx⟩
              exact (r.2.1 (hrx.symm ▸ x.2)).elim
          · rintro ⟨e', he', hxe'⟩
            exact ⟨e'.map Subtype.val, Finset.mem_union_left _ (Finset.mem_image_of_mem _ he'),
              Sym2.mem_map.mpr ⟨x, hxe', rfl⟩⟩
        · intro x
          constructor
          · rintro ⟨e, he, hxe⟩
            rcases Finset.mem_union.mp he with h | h
            · rcases Finset.mem_image.mp h with ⟨e', _, rfl⟩
              rcases Sym2.mem_map.mp hxe with ⟨u, _, hux⟩
              exact (x.2.1 (hux ▸ u.2)).elim
            · rcases Finset.mem_image.mp h with ⟨e', he', rfl⟩
              rcases Sym2.mem_map.mp hxe with ⟨y, hy, hyx⟩
              exact ⟨e', he', (Subtype.ext hyx) ▸ hy⟩
          · rintro ⟨e', he', hxe'⟩
            exact ⟨e'.map Subtype.val, Finset.mem_union_right _ (Finset.mem_image_of_mem _ he'),
              Sym2.mem_map.mpr ⟨x, hxe', rfl⟩⟩
      have hnu_split : maxMatchingSize G = maxMatchingSize (G.induce E) + maxMatchingSize (G.induce R) := by
        obtain ⟨M, hM, hMc⟩ := exists_isMaximumMatching G
        obtain ⟨ME0, hME0, hME0c⟩ := exists_isMaximumMatching (G.induce E)
        obtain ⟨MR0, hMR0, hMR0c⟩ := exists_isMaximumMatching (G.induce R)
        obtain ⟨ME, MR, hME, hMR, hsum, _, _⟩ := hsplit_M M hM.1
        obtain ⟨M', hM', hM'c, _, _⟩ := hmerge_M ME0 MR0 hME0.1 hMR0.1
        have h1 : ME.card ≤ ME0.card := hME0.2 ME hME
        have h2 : MR.card ≤ MR0.card := hMR0.2 MR hMR
        have h3 : M'.card ≤ M.card := hM.2 M' hM'
        omega
      -- `G[R]` has a perfect matching!
      have hPM_R : HasPerfectMatching (G.induce R) := by
        obtain ⟨ME0, hME0, hME0c⟩ := exists_isMaximumMatching (G.induce E)
        obtain ⟨MR0, hMR0, hMR0c⟩ := exists_isMaximumMatching (G.induce R)
        obtain ⟨M0, hM0, hM0c, _, hsatR⟩ := hmerge_M ME0 MR0 hME0.1 hMR0.1
        have hM0_max : IsMaximumMatching G M0 := by
          rw [isMaximumMatching_iff_card]; exact ⟨hM0, by omega⟩
        refine ⟨MR0, hMR0.1, fun r => ?_⟩
        by_contra hu
        have hu0 : ¬ matchingSaturates M0 r.1 := fun h => hu ((hsatR r).mp h)
        exact r.2.1 ⟨M0, hM0_max, hu0⟩
      -- Every vertex of `G[E]` is exposable in `G[E]`!
      have hall_E : ∀ x : {v : W // v ∈ E}, x ∈ geExposable (G.induce E) := by
        intro x
        rcases x.2 with ⟨M, hM, hxu⟩
        obtain ⟨ME, MR, hME, hMR, hsum, hsatE, _⟩ := hsplit_M M hM.1
        have hMc : M.card = maxMatchingSize G := ((isMaximumMatching_iff_card G).mp hM).2
        obtain ⟨ME0, hME0, hME0c⟩ := exists_isMaximumMatching (G.induce E)
        obtain ⟨MR0, hMR0, hMR0c⟩ := exists_isMaximumMatching (G.induce R)
        have h1 : ME.card ≤ ME0.card := hME0.2 ME hME
        have h2 : MR.card ≤ MR0.card := hMR0.2 MR hMR
        have hME_max : IsMaximumMatching (G.induce E) ME := by
          rw [isMaximumMatching_iff_card]; exact ⟨hME, by omega⟩
        exact ⟨ME, hME_max, fun h => hxu ((hsatE x).mp h)⟩
      -- Each component `c` of `G[E]` is connected and all-exposable!
      have hcomp_props : ∀ c : (G.induce E).ConnectedComponent,
          Odd c.supp.ncard ∧ IsFactorCritical ((G.induce E).induce c.supp) ∧
          2 * maxMatchingSize ((G.induce E).induce c.supp) + 1 = c.supp.ncard := by
        intro c
        haveI : Nonempty c.supp := c.nonempty_supp.to_subtype
        have hconn_c : ((G.induce E).induce c.supp).Connected := by
          refine ⟨fun u v => ?_⟩
          have hr : (G.induce E).Reachable u.1 v.1 :=
            SimpleGraph.ConnectedComponent.exact (u.2.trans v.2.symm)
          rcases hr with ⟨p⟩
          have hlift_p : ∀ {a b : {v : W // v ∈ E}} (q : (G.induce E).Walk a b)
              (ha : a ∈ c.supp), ((G.induce E).induce c.supp).Reachable ⟨a, ha⟩
                ⟨b, by rw [← ha]; exact SimpleGraph.ConnectedComponent.sound q.reachable.symm⟩ := by
            intro a b q
            induction q with
            | nil => intro ha; exact SimpleGraph.Reachable.refl _
            | @cons u1 u2 _ hadj q' ih =>
              intro ha
              have hb' : u2 ∈ c.supp := by
                rw [← ha]; exact SimpleGraph.ConnectedComponent.sound hadj.symm.reachable
              have hadj' : ((G.induce E).induce c.supp).Adj ⟨u1, ha⟩ ⟨u2, hb'⟩ := hadj
              exact hadj'.reachable.trans (ih hb')
          exact hlift_p p u.2
        have hall_c : ∀ x : c.supp, x ∈ geExposable ((G.induce E).induce c.supp) := by
          intro x
          rcases hall_E x.1 with ⟨ME, hME, hxu⟩
          let Mc : Finset (Sym2 c.supp) := Finset.univ.filter (fun e => e.map Subtype.val ∈ ME)
          have hMc_m : IsGraphMatching ((G.induce E).induce c.supp) Mc := by
            refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne z hz₁ hz₂ => ?_⟩
            · have hm := hME.1.1 _ (Finset.mem_filter.mp he).2
              induction e using Sym2.ind with | _ a b => exact hm
            · exact hME.1.2 _ (Finset.mem_filter.mp he₁).2 _ (Finset.mem_filter.mp he₂).2
                (fun h => hne (Sym2.map.injective Subtype.val_injective h)) z.1
                (Sym2.mem_map.mpr ⟨z, hz₁, rfl⟩) (Sym2.mem_map.mpr ⟨z, hz₂, rfl⟩)
          have hMc_max : IsMaximumMatching ((G.induce E).induce c.supp) Mc := by
            refine ⟨hMc_m, fun Mc' hMc' => ?_⟩
            -- Swap `Mc` for `Mc'` inside `ME`!
            let ME_out : Finset (Sym2 {v : W // v ∈ E}) :=
              ME.filter (fun e => ∀ y ∈ e, y ∉ c.supp)
            let Ic' : Finset (Sym2 {v : W // v ∈ E}) := Mc'.image (Sym2.map Subtype.val)
            let Ic : Finset (Sym2 {v : W // v ∈ E}) := Mc.image (Sym2.map Subtype.val)
            have hIc_c : Ic.card = Mc.card := Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
            have hIc'_c : Ic'.card = Mc'.card := Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
            have hdisj_in : Disjoint ME_out Ic := by
              rw [Finset.disjoint_left]; intro e h1 h2
              rcases Finset.mem_image.mp h2 with ⟨e', _, rfl⟩
              induction e' using Sym2.ind with
              | _ a _ => exact (Finset.mem_filter.mp h1).2 a.1 (Sym2.mem_mk_left _ _) a.2
            have hdisj_in' : Disjoint ME_out Ic' := by
              rw [Finset.disjoint_left]; intro e h1 h2
              rcases Finset.mem_image.mp h2 with ⟨e', _, rfl⟩
              induction e' using Sym2.ind with
              | _ a _ => exact (Finset.mem_filter.mp h1).2 a.1 (Sym2.mem_mk_left _ _) a.2
            have hunion_ME : ME_out ∪ Ic = ME := by
              ext e; simp only [ME_out, Ic, Mc, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
                Finset.mem_univ, true_and]
              constructor
              · rintro (⟨h, _⟩ | ⟨_, h, rfl⟩); exact h; exact h
              · intro heM
                have hedge := hME.1.1 e heM
                induction e using Sym2.ind with
                | _ a b =>
                  have hedge' : (G.induce E).Adj a b := hedge
                  by_cases ha : a ∈ c.supp
                  · have hb : b ∈ c.supp := by
                      rw [← ha]; exact SimpleGraph.ConnectedComponent.sound hedge'.symm.reachable
                    exact Or.inr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), heM, rfl⟩
                  · have hb : b ∉ c.supp := fun h => ha (by
                      rw [← h]; exact SimpleGraph.ConnectedComponent.sound hedge'.reachable)
                    refine Or.inl ⟨heM, fun y hy => ?_⟩
                    rcases Sym2.mem_iff.mp hy with rfl | rfl; exact ha; exact hb
            have hME'_m : IsGraphMatching (G.induce E) (ME_out ∪ Ic') := by
              refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne z hz₁ hz₂ => ?_⟩
              · rcases Finset.mem_union.mp he with h | h
                · exact hME.1.1 e (Finset.mem_filter.mp h).1
                · rcases Finset.mem_image.mp h with ⟨e', he', rfl⟩
                  have hm := hMc'.1 e' he'; induction e' using Sym2.ind with | _ a b => exact hm
              · rcases Finset.mem_union.mp he₁ with h1 | h1 <;> rcases Finset.mem_union.mp he₂ with h2 | h2
                · exact hME.1.2 e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1 hne z hz₁ hz₂
                · rcases Finset.mem_image.mp h2 with ⟨e₂', _, rfl⟩
                  rcases Sym2.mem_map.mp hz₂ with ⟨y, _, rfl⟩
                  exact (Finset.mem_filter.mp h1).2 y.1 hz₁ y.2
                · rcases Finset.mem_image.mp h1 with ⟨e₁', _, rfl⟩
                  rcases Sym2.mem_map.mp hz₁ with ⟨y, _, rfl⟩
                  exact (Finset.mem_filter.mp h2).2 y.1 hz₂ y.2
                · rcases Finset.mem_image.mp h1 with ⟨e₁', he₁', rfl⟩
                  rcases Finset.mem_image.mp h2 with ⟨e₂', he₂', rfl⟩
                  rcases Sym2.mem_map.mp hz₁ with ⟨x₁, hx₁, rfl⟩
                  rcases Sym2.mem_map.mp hz₂ with ⟨x₂, hx₂, hxeq⟩
                  exact hMc'.2 e₁' he₁' e₂' he₂' (fun h => hne (congrArg _ h)) x₁ hx₁ ((Subtype.ext hxeq.symm) ▸ hx₂)
            have hle := hME.2 (ME_out ∪ Ic') hME'_m
            rw [Finset.card_union_of_disjoint hdisj_in', hIc'_c, ← hunion_ME,
              Finset.card_union_of_disjoint hdisj_in, hIc_c] at hle
            omega
          exact ⟨Mc, hMc_max, fun ⟨e, he, hxe⟩ =>
            hxu ⟨e.map Subtype.val, (Finset.mem_filter.mp he).2, Sym2.mem_map.mpr ⟨x, hxe, rfl⟩⟩⟩
        have hres := connected_all_exposable_factorCritical ((G.induce E).induce c.supp) hconn_c hall_c
        rw [card_subtype_eq_ncard] at hres
        exact hres
      -- Now assemble `2 * maxMatchingSize G + odd(G[E]) = Fintype.card W + 0`!
      have h2nuE : 2 * maxMatchingSize (G.induce E) + oddComponentsCount (G.induce E) = E.ncard := by
        -- Build a matching of `G[E]` from one max matching per component `c`
        have hpick : ∀ c : (G.induce E).ConnectedComponent,
            ∃ Mc : Finset (Sym2 {v : W // v ∈ E}), IsGraphMatching (G.induce E) Mc ∧
              (∀ e ∈ Mc, ∀ y ∈ e, y ∈ c.supp) ∧ 2 * Mc.card + 1 = c.supp.ncard := by
          intro c
          obtain ⟨M0, hM0, hM0c⟩ := exists_isMaximumMatching ((G.induce E).induce c.supp)
          refine ⟨M0.image (Sym2.map Subtype.val), ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne z hz₁ hz₂ => ?_⟩,
            ?_, ?_⟩
          · rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
            have hm := hM0.1.1 e' he'; induction e' using Sym2.ind with | _ a b => exact hm
          · rcases Finset.mem_image.mp he₁ with ⟨e₁', he₁', rfl⟩
            rcases Finset.mem_image.mp he₂ with ⟨e₂', he₂', rfl⟩
            rcases Sym2.mem_map.mp hz₁ with ⟨x₁, hx₁, rfl⟩
            rcases Sym2.mem_map.mp hz₂ with ⟨x₂, hx₂, hxeq⟩
            exact hM0.1.2 e₁' he₁' e₂' he₂' (fun h => hne (congrArg _ h)) x₁ hx₁ ((Subtype.ext hxeq.symm) ▸ hx₂)
          · intro e he y hy
            rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
            rcases Sym2.mem_map.mp hy with ⟨z, _, rfl⟩
            exact z.2
          · rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective), hM0c]
            exact (hcomp_props c).2.2
        choose Mc hMc_m hMc_in hMc_c using hpick
        let Mall : Finset (Sym2 {v : W // v ∈ E}) := Finset.univ.biUnion Mc
        have hdisj_c : ∀ c₁ c₂ : (G.induce E).ConnectedComponent, c₁ ≠ c₂ → Disjoint (Mc c₁) (Mc c₂) := by
          intro c₁ c₂ hne
          rw [Finset.disjoint_left]; intro e h1 h2
          induction e using Sym2.ind with
          | _ a _ =>
            have ha1 := hMc_in c₁ _ h1 a (Sym2.mem_mk_left _ _)
            have ha2 := hMc_in c₂ _ h2 a (Sym2.mem_mk_left _ _)
            exact hne (ha1.symm.trans ha2)
        have hMall_m : IsGraphMatching (G.induce E) Mall := by
          refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne z hz₁ hz₂ => ?_⟩
          · rcases Finset.mem_biUnion.mp he with ⟨c, _, hc⟩; exact (hMc_m c).1 e hc
          · rcases Finset.mem_biUnion.mp he₁ with ⟨c₁, _, h1⟩
            rcases Finset.mem_biUnion.mp he₂ with ⟨c₂, _, h2⟩
            by_cases hcc : c₁ = c₂
            · subst hcc; exact (hMc_m c₁).2 e₁ h1 e₂ h2 hne z hz₁ hz₂
            · exact hcc ((hMc_in c₁ e₁ h1 z hz₁).symm.trans (hMc_in c₂ e₂ h2 z hz₂))
        have hMall_card : Mall.card = ∑ c : (G.induce E).ConnectedComponent, (Mc c).card :=
          Finset.card_biUnion (fun c₁ _ c₂ _ hne => hdisj_c c₁ c₂ hne)
        have hodd_all : oddComponentsCount (G.induce E) = Fintype.card (G.induce E).ConnectedComponent := by
          unfold oddComponentsCount
          have hu : {c : (G.induce E).ConnectedComponent | Odd c.supp.ncard} = Set.univ := by
            ext c; exact ⟨fun _ => trivial, fun _ => (hcomp_props c).1⟩
          rw [hu, Set.ncard_univ, Nat.card_eq_fintype_card]
        have h2Mall : 2 * Mall.card + oddComponentsCount (G.induce E) = E.ncard := by
          rw [hMall_card, Finset.mul_sum, hodd_all]
          have hsum := sum_comp_ncard_eq_card (G.induce E)
          rw [card_subtype_eq_ncard] at hsum
          rw [← hsum]
          have h1 : (∑ c : (G.induce E).ConnectedComponent, (2 * (Mc c).card + 1)) =
              (∑ c : (G.induce E).ConnectedComponent, 2 * (Mc c).card) +
                Fintype.card (G.induce E).ConnectedComponent := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ]
          rw [← h1]
          exact Finset.sum_congr rfl fun c _ => hMc_c c
        obtain ⟨MEmax, hMEmax, hMEmaxc⟩ := exists_isMaximumMatching (G.induce E)
        have hge : Mall.card ≤ MEmax.card := hMEmax.2 Mall hMall_m
        have hle := (tutte_berge_accounting (G.induce E) ∅ hMEmax.1).1
        have hodd_empty : oddComponentsCount ((G.induce E).induce {v : {x : W // x ∈ E} | v ∉ (∅ : Finset _)}) =
            oddComponentsCount (G.induce E) := by
          let iso0 : ((G.induce E).induce {v : {x : W // x ∈ E} | v ∉ (∅ : Finset _)}) ≃g (G.induce E) :=
            { toFun := Subtype.val
              invFun := fun x => ⟨x, Finset.notMem_empty x⟩
              left_inv := fun _ => Subtype.ext rfl
              right_inv := fun _ => rfl
              map_rel_iff' := Iff.rfl }
          let fC := SimpleGraph.ConnectedComponent.map iso0.toHom
          let gC := SimpleGraph.ConnectedComponent.map iso0.symm.toHom
          have hfg : Function.LeftInverse gC fC := fun c => by
            obtain ⟨u, rfl⟩ := c.exists_rep
            rfl
          have hgf : Function.RightInverse gC fC := fun c => by
            obtain ⟨u, rfl⟩ := c.exists_rep
            rfl
          have hnc : ∀ c, c.supp.ncard = (fC c).supp.ncard := fun c => by
            rw [← card_subtype_eq_ncard, ← card_subtype_eq_ncard]
            exact Fintype.card_congr
              { toFun := fun x => ⟨x.1.1, by
                  have h1 : fC (((G.induce E).induce {v : {x : W // x ∈ E} | v ∉ (∅ : Finset _)}).connectedComponentMk x.1) = fC c :=
                    congrArg fC x.2
                  exact h1⟩
                invFun := fun y => ⟨iso0.symm y.1, by
                  have h1 : gC ((G.induce E).connectedComponentMk y.1) = gC (fC c) := congrArg gC y.2
                  rw [hfg] at h1; exact h1⟩
                left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
                right_inv := fun _ => Subtype.ext rfl }
          unfold oddComponentsCount
          rw [← card_subtype_eq_ncard, ← card_subtype_eq_ncard]
          convert Fintype.card_congr
            { toFun := fun c : {c : ((G.induce E).induce {v : {x : W // x ∈ E} | v ∉ (∅ : Finset _)}).ConnectedComponent | Odd c.supp.ncard} =>
                ⟨fC c.1, by show Odd (fC c.1).supp.ncard; rw [← hnc c.1]; exact c.2⟩
              invFun := fun c : {c : (G.induce E).ConnectedComponent | Odd c.supp.ncard} =>
                ⟨gC c.1, by
                  show Odd (gC c.1).supp.ncard
                  have h := hnc (gC c.1); rw [hgf] at h; rw [h]; exact c.2⟩
              left_inv := fun _ => Subtype.ext (hfg _)
              right_inv := fun _ => Subtype.ext (hgf _) }
        rw [hodd_empty, card_subtype_eq_ncard, Finset.card_empty, add_zero] at hle
        omega
      have h2nuR : 2 * maxMatchingSize (G.induce R) = R.ncard := by
        rcases hPM_R with ⟨MR, hMR⟩
        have h2 := two_mul_card_eq_of_perfect (G.induce R) hMR
        rw [card_subtype_eq_ncard] at h2
        obtain ⟨MRmax, hMRmax, hMRmaxc⟩ := exists_isMaximumMatching (G.induce R)
        have h1 : MR.card ≤ MRmax.card := hMRmax.2 MR hMR.1
        have h3 := two_mul_card_le_of_matching (G.induce R) hMRmax.1
        rw [card_subtype_eq_ncard] at h3
        omega
      have hER_sum : E.ncard + R.ncard = Fintype.card W := by
        have hd : Disjoint E R := Set.disjoint_left.mpr fun v hvE hvR => hvR.1 hvE
        have hu : E ∪ R = Set.univ := by
          ext v; simp only [Set.mem_union, Set.mem_univ, iff_true]
          by_cases hv : v ∈ E
          · exact Or.inl hv
          · exact Or.inr ⟨hv, by change v ∉ A; rw [hA_empty]; exact id⟩
        rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), hu, Set.ncard_univ,
          Nat.card_eq_fintype_card]
      have hAnc0 : A.ncard = 0 := by rw [hA_empty, Set.ncard_empty]
      refine ⟨fun c => ⟨(hcomp_props c).1, (hcomp_props c).2.1⟩, hPM_R, ?_⟩
      omega

/-- Helper: `odd(G - A) = odd(G[E])` whenever `G[R]` has a perfect matching and no edge joins `E` to `R`. -/
private lemma odd_sdiff_A_eq_odd_E {W : Type*} [Fintype W] (G : SimpleGraph W)
    (hPM_R : HasPerfectMatching (G.induce (geRemainder G))) :
    let Afin : Finset W := Finset.univ.filter (fun v => v ∈ geNeighbors G)
    oddComponentsCount (G.induce {v : W | v ∉ Afin}) = oddComponentsCount (G.induce (geExposable G)) := by
  intro Afin
  let E := geExposable G
  let A := geNeighbors G
  let R := geRemainder G
  let F := G.induce {v : W | v ∉ Afin}
  have hnoER : ∀ e ∈ E, ∀ r ∈ R, ¬ G.Adj e r := fun e he r hr hadj => hr.2 ⟨hr.1, e, he, hadj.symm⟩
  have hnotA_iff : ∀ v : W, v ∉ Afin ↔ v ∈ E ∨ v ∈ R := by
    intro v
    have hA : v ∈ Afin ↔ v ∈ A := by
      simp only [Afin, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    rw [hA]
    constructor
    · intro h
      by_cases he : v ∈ E
      · exact Or.inl he
      · exact Or.inr ⟨he, h⟩
    · rintro (he | ⟨_, ha⟩)
      · exact fun ha => ha.1 he
      · exact ha
  -- Every component `c` of `F` lies either completely in `E` or completely in `R`.
  have hcomp_pure : ∀ (c : F.ConnectedComponent),
      (∀ v : {x : W | x ∉ Afin}, v ∈ c.supp → v.1 ∈ E) ∨
      (∀ v : {x : W | x ∉ Afin}, v ∈ c.supp → v.1 ∈ R) := by
    intro c
    obtain ⟨v0, hv0⟩ := c.nonempty_supp
    have hstep : ∀ {a b : {x : W | x ∉ Afin}}, F.Adj a b → (a.1 ∈ E ↔ b.1 ∈ E) := by
      intro a b hab
      constructor
      · intro haE
        rcases (hnotA_iff b.1).mp b.2 with hbE | hbR
        · exact hbE
        · exact (hnoER a.1 haE b.1 hbR hab).elim
      · intro hbE
        rcases (hnotA_iff a.1).mp a.2 with haE | haR
        · exact haE
        · exact (hnoER b.1 hbE a.1 haR hab.symm).elim
    have hreach : ∀ {a b : {x : W | x ∉ Afin}}, F.Reachable a b → (a.1 ∈ E ↔ b.1 ∈ E) := by
      intro a b ⟨p⟩
      induction p with
      | nil => exact Iff.rfl
      | cons hadj _ ih => exact (hstep hadj).trans ih
    rcases (hnotA_iff v0.1).mp v0.2 with h0E | h0R
    · left; intro v hv
      exact (hreach (SimpleGraph.ConnectedComponent.exact (hv0.trans hv.symm))).mp h0E
    · right; intro v hv
      have hnotE : v.1 ∉ E := fun hvE =>
        h0R.1 ((hreach (SimpleGraph.ConnectedComponent.exact (hv0.trans hv.symm))).mpr hvE)
      rcases (hnotA_iff v.1).mp v.2 with h | h
      · exact (hnotE h).elim
      · exact h
  -- Components lying in `R` have EVEN cardinality (since `G[R]` has a perfect matching)!
  have hR_even : ∀ c : F.ConnectedComponent,
      (∀ v : {x : W | x ∉ Afin}, v ∈ c.supp → v.1 ∈ R) → ¬ Odd c.supp.ncard := by
    intro c hcR hodd
    rcases hPM_R with ⟨MR, hMR⟩
    -- Lift `MR` to a matching of `G` and apply `odd_comp_has_escape`!
    let MG : Finset (Sym2 W) := MR.image (Sym2.map Subtype.val)
    have hMG : IsGraphMatching G MG := by
      refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne x hx₁ hx₂ => ?_⟩
      · rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
        have hm := hMR.1.1 e' he'; induction e' using Sym2.ind with | _ a b => exact hm
      · rcases Finset.mem_image.mp he₁ with ⟨e₁', he₁', rfl⟩
        rcases Finset.mem_image.mp he₂ with ⟨e₂', he₂', rfl⟩
        rcases Sym2.mem_map.mp hx₁ with ⟨x₁, hx₁', rfl⟩
        rcases Sym2.mem_map.mp hx₂ with ⟨x₂, hx₂', hxeq⟩
        exact hMR.1.2 e₁' he₁' e₂' he₂' (fun h => hne (congrArg _ h)) x₁ hx₁' ((Subtype.ext hxeq.symm) ▸ hx₂')
    obtain ⟨v, hvc, hvesc⟩ := odd_comp_has_escape G Afin hMG c hodd
    have hvR : v.1 ∈ R := hcR v hvc
    rcases hvesc with hun | ⟨s, hsA, hvs⟩
    · rcases hMR.2 ⟨v.1, hvR⟩ with ⟨e', he', hve'⟩
      exact hun ⟨e'.map Subtype.val, Finset.mem_image_of_mem _ he', Sym2.mem_map.mpr ⟨⟨v.1, hvR⟩, hve', rfl⟩⟩
    · rcases Finset.mem_image.mp hvs with ⟨e', _, heq⟩
      have hs_in : s ∈ e'.map Subtype.val := heq ▸ Sym2.mem_mk_right _ _
      rcases Sym2.mem_map.mp hs_in with ⟨r, _, hrs⟩
      exact r.2.2 (hrs.symm ▸ (Finset.mem_filter.mp hsA).2)
  -- Bijection between odd components of `F` and odd components of `G[E]`!
  let ι : (G.induce E) →g F :=
    { toFun := fun x => ⟨x.1, (hnotA_iff x.1).mpr (Or.inl x.2)⟩
      map_rel' := fun h => h }
  let mapC := SimpleGraph.ConnectedComponent.map ι
  have hmap_supp : ∀ (cE : (G.induce E).ConnectedComponent) (x : {v : W // v ∈ E}),
      x ∈ cE.supp ↔ ι x ∈ (mapC cE).supp := by
    intro cE x
    constructor
    · intro hx; change F.connectedComponentMk (ι x) = mapC cE; rw [← hx]; rfl
    · intro hx
      obtain ⟨y, hy⟩ := cE.nonempty_supp
      have hreachF : F.Reachable (ι y) (ι x) :=
        SimpleGraph.ConnectedComponent.exact ((show ι y ∈ (mapC cE).supp by rw [← hy]; rfl).trans hx.symm)
      rcases hreachF with ⟨p⟩
      have hlift : ∀ {a b : {v : W | v ∉ Afin}} (q : F.Walk a b) (ha : a.1 ∈ E),
          ∃ hb : b.1 ∈ E, (G.induce E).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
        intro a b q
        induction q with
        | nil => intro ha; exact ⟨ha, SimpleGraph.Reachable.refl _⟩
        | @cons u1 u2 _ hadj _ ih =>
          intro ha
          have hb1 : u2.1 ∈ E := by
            rcases (hnotA_iff u2.1).mp u2.2 with h | h
            · exact h
            · exact (hnoER u1.1 ha u2.1 h hadj).elim
          rcases ih hb1 with ⟨hb2, hr⟩
          have hadjE : (G.induce E).Adj ⟨u1.1, ha⟩ ⟨u2.1, hb1⟩ := hadj
          exact ⟨hb2, hadjE.reachable.trans hr⟩
      rcases hlift p y.2 with ⟨_, hr⟩
      change (G.induce E).connectedComponentMk x = cE
      rw [← hy]
      exact SimpleGraph.ConnectedComponent.sound hr.symm
  have hmap_ncard : ∀ cE : (G.induce E).ConnectedComponent, cE.supp.ncard = (mapC cE).supp.ncard := by
    intro cE
    rw [← card_subtype_eq_ncard, ← card_subtype_eq_ncard]
    have hE_all : ∀ v : {x : W | x ∉ Afin}, v ∈ (mapC cE).supp → v.1 ∈ E := by
      rcases hcomp_pure (mapC cE) with h | h
      · exact h
      · obtain ⟨y, hy⟩ := cE.nonempty_supp
        have h1 : ι y ∈ (mapC cE).supp := (hmap_supp cE y).mp hy
        exact ((h (ι y) h1).1 y.2).elim
    exact Fintype.card_congr
      { toFun := fun x => ⟨ι x.1, (hmap_supp cE x.1).mp x.2⟩
        invFun := fun v => ⟨⟨v.1.1, hE_all v.1 v.2⟩, (hmap_supp cE ⟨v.1.1, hE_all v.1 v.2⟩).mpr v.2⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  unfold oddComponentsCount
  rw [← card_subtype_eq_ncard, ← card_subtype_eq_ncard]
  convert (Fintype.card_congr ?_).symm
  refine
    { toFun := fun cE => ⟨mapC cE.1, by show Odd (mapC cE.1).supp.ncard; rw [← hmap_ncard cE.1]; exact cE.2⟩
      invFun := fun cF =>
        have hE_cF : ∀ v : {x : W | x ∉ Afin}, v ∈ cF.1.supp → v.1 ∈ E := by
          rcases hcomp_pure cF.1 with h | h
          · exact h
          · exact (hR_even cF.1 h cF.2).elim
        let v0 := cF.1.nonempty_supp.choose
        let hv0 : v0 ∈ cF.1.supp := cF.1.nonempty_supp.choose_spec
        let cE0 := (G.induce E).connectedComponentMk ⟨v0.1, hE_cF v0 hv0⟩
        ⟨cE0, by
          show Odd cE0.supp.ncard
          have heq : mapC cE0 = cF.1 := hv0
          rw [hmap_ncard cE0, heq]; exact cF.2⟩
      left_inv := fun cE => by
        apply Subtype.ext
        have hE_cF : ∀ v : {x : W | x ∉ Afin}, v ∈ (mapC cE.1).supp → v.1 ∈ E := by
          rcases hcomp_pure (mapC cE.1) with h | h
          · exact h
          · exact (hR_even (mapC cE.1) h (by show Odd (mapC cE.1).supp.ncard; rw [← hmap_ncard cE.1]; exact cE.2)).elim
        let v0 := (mapC cE.1).nonempty_supp.choose
        have hv0 : v0 ∈ (mapC cE.1).supp := (mapC cE.1).nonempty_supp.choose_spec
        exact (hmap_supp cE.1 ⟨v0.1, hE_cF v0 hv0⟩).mpr hv0
      right_inv := fun cF => by
        apply Subtype.ext
        exact cF.1.nonempty_supp.choose_spec }

/-! ### Main Graph Theory Theorems -/

/-- **Tutte–Berge upper bound and attainment:** For every `S : Finset V`,
`2 * ν(G) + odd(G - S) ≤ |V| + |S|`, and equality is attained by some `S : Finset V`. -/
theorem tutte_berge (G : SimpleGraph V) :
    (∀ S : Finset V,
      2 * maxMatchingSize G + oddComponentsCount (G.induce {v : V | v ∉ S}) ≤
        Fintype.card V + S.card) ∧
    ∃ S : Finset V,
      2 * maxMatchingSize G + oddComponentsCount (G.induce {v : V | v ∉ S}) =
        Fintype.card V + S.card := by
  obtain ⟨M, hM, hMc⟩ := exists_isMaximumMatching G
  refine ⟨fun S => ?_, ?_⟩
  · have h := (tutte_berge_accounting G S hM.1).1
    omega
  · obtain ⟨_, hPM_R, htb⟩ := gallai_edmonds_core_aux (Fintype.card V) G rfl
    let Afin : Finset V := Finset.univ.filter (fun v => v ∈ geNeighbors G)
    have hAfin_card : Afin.card = (geNeighbors G).ncard := by
      rw [← Set.ncard_coe_finset]; refine congrArg Set.ncard ?_; ext v; simp [Afin]
    refine ⟨Afin, ?_⟩
    rw [odd_sdiff_A_eq_odd_E G hPM_R, hAfin_card]
    exact htb

/-- **Gallai–Edmonds Structure Theorem** (Section 3, Step 1). -/
theorem gallai_edmonds_structure (G : SimpleGraph V) :
    let E := geExposable G
    let A := geNeighbors G
    let R := geRemainder G
    (∀ v : V, v ∈ E ∨ v ∈ A ∨ v ∈ R) ∧
    (Disjoint E A ∧ Disjoint E R ∧ Disjoint A R) ∧
    (∀ e ∈ E, ∀ r ∈ R, ¬ G.Adj e r) ∧
    (∀ c : (G.induce E).ConnectedComponent,
      Odd c.supp.ncard ∧ IsFactorCritical ((G.induce E).induce c.supp)) ∧
    HasPerfectMatching (G.induce R) ∧
    (∃ σ : {a : V // a ∈ A} → (G.induce E).ConnectedComponent,
      Function.Injective σ ∧ ∀ a, ∃ e : {x : V // x ∈ E}, e ∈ (σ a).supp ∧ G.Adj a.1 e.1) ∧
    2 * maxMatchingSize G + oddComponentsCount (G.induce E) = Fintype.card V + A.ncard := by
  intro E A R
  obtain ⟨hcomp_fc, hPM_R, htb⟩ := gallai_edmonds_core_aux (Fintype.card V) G rfl
  have hpart : ∀ v : V, v ∈ E ∨ v ∈ A ∨ v ∈ R := by
    intro v; by_cases h1 : v ∈ E; · exact Or.inl h1
    by_cases h2 : v ∈ A; · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr ⟨h1, h2⟩)
  have hdisj : Disjoint E A ∧ Disjoint E R ∧ Disjoint A R :=
    ⟨Set.disjoint_left.mpr fun _ h1 h2 => h2.1 h1,
     Set.disjoint_left.mpr fun _ h1 h2 => h2.1 h1,
     Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1⟩
  have hnoER : ∀ e ∈ E, ∀ r ∈ R, ¬ G.Adj e r := fun e he r hr hadj =>
    hr.2 ⟨hr.1, e, he, hadj.symm⟩
  -- Construct injective `σ : {a // a ∈ A} → (G.induce E).ConnectedComponent` from ANY maximum matching!
  have hsigma : ∃ σ : {a : V // a ∈ A} → (G.induce E).ConnectedComponent,
      Function.Injective σ ∧ ∀ a, ∃ e : {x : V // x ∈ E}, e ∈ (σ a).supp ∧ G.Adj a.1 e.1 := by
    obtain ⟨M, hM, hMc⟩ := exists_isMaximumMatching G
    let Afin : Finset V := Finset.univ.filter (fun v => v ∈ A)
    have hAfin_card : Afin.card = A.ncard := by
      rw [← Set.ncard_coe_finset]; refine congrArg Set.ncard ?_; ext v; simp [Afin]
    have heq_tb : 2 * M.card + oddComponentsCount (G.induce {v : V | v ∉ Afin}) =
        Fintype.card V + Afin.card := by
      rw [odd_sdiff_A_eq_odd_E G hPM_R, hAfin_card, hMc]; exact htb
    obtain ⟨hA_to_out, hOdd_one, hEven_zero⟩ := (tutte_berge_accounting G Afin hM.1).2 heq_tb
    let F := G.induce {v : V | v ∉ Afin}
    -- Every `a ∈ A` is matched by `M` to a vertex of `E`!
    have hA_to_E : ∀ a : {x : V // x ∈ A}, ∃ e : {x : V // x ∈ E}, s(a.1, e.1) ∈ M := by
      intro a
      have haAfin : a.1 ∈ Afin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
      rcases hA_to_out a.1 haAfin with ⟨v, hvAfin, hav⟩
      have hv_notA : v ∉ A := fun h => hvAfin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      by_cases hvE : v ∈ E
      · exact ⟨⟨v, hvE⟩, hav⟩
      · exfalso
        -- `v ∈ R`, so its component `c` in `F` lies in `R` and is even, contradicting `hEven_zero`!
        let c := F.connectedComponentMk ⟨v, hvAfin⟩
        have hve_mem : (⟨v, hvAfin⟩ : {x : V | x ∉ Afin}) ∈
            Finset.univ.filter (fun w : {x : V | x ∉ Afin} =>
              w ∈ c.supp ∧ (¬ matchingSaturates M w.1 ∨ ∃ s ∈ Afin, s(w.1, s) ∈ M)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Or.inr ⟨a.1, haAfin, by rwa [Sym2.eq_swap]⟩⟩
        have hne0 : (Finset.univ.filter (fun w : {x : V | x ∉ Afin} =>
            w ∈ c.supp ∧ (¬ matchingSaturates M w.1 ∨ ∃ s ∈ Afin, s(w.1, s) ∈ M))).card ≠ 0 :=
          (Finset.card_pos.mpr ⟨_, hve_mem⟩).ne'
        have hodd_c : Odd c.supp.ncard := by
          by_contra hev; exact hne0 (hEven_zero c hev)
        -- Yet every vertex of `c` is in `R` (no edge from `E` to `R`), contradicting `hPM_R`!
        have hvR : v ∈ R := ⟨hvE, hv_notA⟩
        have hcR : ∀ w : {x : V | x ∉ Afin}, w ∈ c.supp → w.1 ∈ R := by
          intro w hw
          have hr : F.Reachable ⟨v, hvAfin⟩ w := SimpleGraph.ConnectedComponent.exact hw.symm
          rcases hr with ⟨p⟩
          have hwalk : ∀ {x y : {z : V | z ∉ Afin}} (q : F.Walk x y), x.1 ∈ R → y.1 ∈ R := by
            intro x y q
            induction q with
            | nil => exact id
            | @cons u1 u2 _ hadj _ ih =>
              intro hxR
              have hy_notE : u2.1 ∉ E := fun h => hnoER u2.1 h u1.1 hxR hadj.symm
              have hy_notA : u2.1 ∉ A := fun h => u2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              exact ih ⟨hy_notE, hy_notA⟩
          exact hwalk p hvR
        rcases hPM_R with ⟨MR, hMR⟩
        let MG : Finset (Sym2 V) := MR.image (Sym2.map Subtype.val)
        have hMG : IsGraphMatching G MG := by
          refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne z hz₁ hz₂ => ?_⟩
          · rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
            have hm := hMR.1.1 e' he'; induction e' using Sym2.ind with | _ u₁ u₂ => exact hm
          · rcases Finset.mem_image.mp he₁ with ⟨e₁', he₁', rfl⟩
            rcases Finset.mem_image.mp he₂ with ⟨e₂', he₂', rfl⟩
            rcases Sym2.mem_map.mp hz₁ with ⟨x₁, hx₁', rfl⟩
            rcases Sym2.mem_map.mp hz₂ with ⟨x₂, hx₂', hxeq⟩
            exact hMR.1.2 e₁' he₁' e₂' he₂' (fun h => hne (congrArg _ h)) x₁ hx₁' ((Subtype.ext hxeq.symm) ▸ hx₂')
        obtain ⟨u, huc, huesc⟩ := odd_comp_has_escape G Afin hMG c hodd_c
        rcases huesc with hun | ⟨s, hs, hus⟩
        · rcases hMR.2 ⟨u.1, hcR u huc⟩ with ⟨e', he', hue'⟩
          exact hun ⟨e'.map Subtype.val, Finset.mem_image_of_mem _ he',
            Sym2.mem_map.mpr ⟨⟨u.1, hcR u huc⟩, hue', rfl⟩⟩
        · rcases Finset.mem_image.mp hus with ⟨e', _, heq⟩
          rcases Sym2.mem_map.mp (heq ▸ Sym2.mem_mk_right _ _) with ⟨r, _, hrs⟩
          exact r.2.2 (hrs.symm ▸ (Finset.mem_filter.mp hs).2)
    choose eOf heOf using hA_to_E
    let σ : {a : V // a ∈ A} → (G.induce E).ConnectedComponent :=
      fun a => (G.induce E).connectedComponentMk (eOf a)
    refine ⟨σ, fun a₁ a₂ heq => ?_, fun a => ⟨eOf a, rfl, hM.1.1 _ (heOf a)⟩⟩
    -- Both `eOf a₁` and `eOf a₂` lie in the same component of `G[E]` (hence of `F`)!
    have hreachE : (G.induce E).Reachable (eOf a₁) (eOf a₂) :=
      SimpleGraph.ConnectedComponent.exact heq
    let ι : (G.induce E) →g F :=
      { toFun := fun x => ⟨x.1, fun h => (Finset.mem_filter.mp h).2.1 x.2⟩
        map_rel' := fun h => h }
    let cF := F.connectedComponentMk (ι (eOf a₁))
    have hcF2 : ι (eOf a₂) ∈ cF.supp :=
      SimpleGraph.ConnectedComponent.sound (hreachE.map ι).symm
    have hodd_cF : Odd cF.supp.ncard := by
      -- `cF` has the same vertex set as `σ a₁`!
      have hsupp_eq : ∀ x : {v : V // v ∈ E}, x ∈ (σ a₁).supp → ι x ∈ cF.supp := fun x hx =>
        SimpleGraph.ConnectedComponent.sound ((SimpleGraph.ConnectedComponent.exact hx.symm).map ι).symm
      have hE_all : ∀ w : {v : V | v ∉ Afin}, w ∈ cF.supp → w.1 ∈ E := by
        intro w hw
        rcases SimpleGraph.ConnectedComponent.exact hw.symm with ⟨p⟩
        have hwalk : ∀ {x y : {z : V | z ∉ Afin}} (q : F.Walk x y), x.1 ∈ E → y.1 ∈ E := by
          intro x y q
          induction q with
          | nil => exact id
          | @cons u1 u2 _ hadj _ ih =>
            intro hxE
            have hyE : u2.1 ∈ E := by
              by_contra hy_notE
              have hy_notA : u2.1 ∉ A := fun h => u2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              exact hnoER u1.1 hxE u2.1 ⟨hy_notE, hy_notA⟩ hadj
            exact ih hyE
        exact hwalk p (eOf a₁).2
      have hnc : (σ a₁).supp.ncard = cF.supp.ncard := by
        rw [← card_subtype_eq_ncard, ← card_subtype_eq_ncard]
        exact Fintype.card_congr
          { toFun := fun x => ⟨ι x.1, hsupp_eq x.1 x.2⟩
            invFun := fun w => ⟨⟨w.1.1, hE_all w.1 w.2⟩, by
              rcases SimpleGraph.ConnectedComponent.exact w.2.symm with ⟨p⟩
              have hlift : ∀ {x y : {z : V | z ∉ Afin}} (q : F.Walk x y) (hx : x.1 ∈ E),
                  ∃ hy : y.1 ∈ E, (G.induce E).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
                intro x y q
                induction q with
                | nil => intro hx; exact ⟨hx, SimpleGraph.Reachable.refl _⟩
                | @cons u1 u2 _ hadj _ ih =>
                  intro hx
                  have hyE : u2.1 ∈ E := by
                    by_contra hy_notE
                    have hy_notA : u2.1 ∉ A := fun h => u2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                    exact hnoER u1.1 hx u2.1 ⟨hy_notE, hy_notA⟩ hadj
                  rcases ih hyE with ⟨hzE, hr⟩
                  have hadjE : (G.induce E).Adj ⟨u1.1, hx⟩ ⟨u2.1, hyE⟩ := hadj
                  exact ⟨hzE, hadjE.reachable.trans hr⟩
              rcases hlift p (eOf a₁).2 with ⟨_, hr⟩
              exact SimpleGraph.ConnectedComponent.sound hr.symm⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
      rw [← hnc]; exact (hcomp_fc (σ a₁)).1
    have hcard1 := hOdd_one cF hodd_cF
    rcases Finset.card_eq_one.mp hcard1 with ⟨u, hu⟩
    have hm1 : ι (eOf a₁) ∈ ({u} : Finset _) := hu ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, rfl, Or.inr ⟨a₁.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₁.2⟩,
        by rw [Sym2.eq_swap]; exact heOf a₁⟩⟩
    have hm2 : ι (eOf a₂) ∈ ({u} : Finset _) := hu ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hcF2, Or.inr ⟨a₂.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₂.2⟩,
        by rw [Sym2.eq_swap]; exact heOf a₂⟩⟩
    have he_eq : eOf a₁ = eOf a₂ := Subtype.ext (congrArg (fun z : {v : V | v ∉ Afin} => z.1)
      ((Finset.mem_singleton.mp hm1).trans (Finset.mem_singleton.mp hm2).symm))
    exact Subtype.ext (matching_unique_partner G hM.1 (by rw [Sym2.eq_swap]; exact heOf a₁)
      (by rw [Sym2.eq_swap, he_eq]; exact heOf a₂))
  exact ⟨hpart, hdisj, hnoER, hcomp_fc, hPM_R, hsigma, htb⟩

/-- Consequence: in any maximum matching `M` of `G`, every vertex of `A` is matched to a vertex
of `E`, no edge joins `R` to `A ∪ E`, and every vertex of `R` is matched inside `R`. -/
theorem maximum_matching_gallai_edmonds (G : SimpleGraph V) {M : Finset (Sym2 V)}
    (hM : IsMaximumMatching G M) :
    (∀ v : V, v ∉ geExposable G → matchingSaturates M v) ∧
    (∀ r ∈ geRemainder G, ∃ r' ∈ geRemainder G, s(r, r') ∈ M) ∧
    (∀ a ∈ geNeighbors G, ∃ e ∈ geExposable G, s(a, e) ∈ M) ∧
    (∀ c : (G.induce (geExposable G)).ConnectedComponent,
      (Finset.univ.filter (fun e : {x : V // x ∈ geExposable G} =>
        e ∈ c.supp ∧ (¬ matchingSaturates M e.1 ∨ ∃ a ∈ geNeighbors G, s(a, e.1) ∈ M))).card = 1) := by
  let E := geExposable G
  let A := geNeighbors G
  let R := geRemainder G
  obtain ⟨_, _, hnoER, hcomp_fc, hPM_R, _, htb⟩ := gallai_edmonds_structure G
  have hMc : M.card = maxMatchingSize G := ((isMaximumMatching_iff_card G).mp hM).2
  let Afin : Finset V := Finset.univ.filter (fun v => v ∈ A)
  have hAfin_card : Afin.card = A.ncard := by
    rw [← Set.ncard_coe_finset]; refine congrArg Set.ncard ?_; ext v; simp [Afin]
  have heq_tb : 2 * M.card + oddComponentsCount (G.induce {v : V | v ∉ Afin}) =
      Fintype.card V + Afin.card := by
    rw [odd_sdiff_A_eq_odd_E G hPM_R, hAfin_card, hMc]; exact htb
  obtain ⟨hA_to_out, hOdd_one, hEven_zero⟩ := (tutte_berge_accounting G Afin hM.1).2 heq_tb
  let F := G.induce {v : V | v ∉ Afin}
  have hnotE_sat : ∀ v : V, v ∉ E → matchingSaturates M v := fun v hv => by
    by_contra hu; exact hv ⟨M, hM, hu⟩
  have hR_even_comp : ∀ (r : V) (hr : r ∈ R),
      ¬ Odd (F.connectedComponentMk ⟨r, fun h => hr.2 (Finset.mem_filter.mp h).2⟩).supp.ncard := by
    intro r hr hodd
    let hrA : r ∉ Afin := fun h => hr.2 (Finset.mem_filter.mp h).2
    let c := F.connectedComponentMk ⟨r, hrA⟩
    have hcR : ∀ w : {x : V | x ∉ Afin}, w ∈ c.supp → w.1 ∈ R := by
      intro w hw
      rcases SimpleGraph.ConnectedComponent.exact hw.symm with ⟨p⟩
      have hwalk : ∀ {x y : {z : V | z ∉ Afin}} (q : F.Walk x y), x.1 ∈ R → y.1 ∈ R := by
        intro x y q
        induction q with
        | nil => exact id
        | @cons u1 u2 _ hadj _ ih =>
          intro hxR
          have hy_notE : u2.1 ∉ E := fun h => hnoER u2.1 h u1.1 hxR hadj.symm
          have hy_notA : u2.1 ∉ A := fun h => u2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          exact ih ⟨hy_notE, hy_notA⟩
      exact hwalk p hr
    rcases hPM_R with ⟨MR, hMR⟩
    let MG : Finset (Sym2 V) := MR.image (Sym2.map Subtype.val)
    have hMG : IsGraphMatching G MG := by
      refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne z hz₁ hz₂ => ?_⟩
      · rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
        have hm := hMR.1.1 e' he'; induction e' using Sym2.ind with | _ u₁ u₂ => exact hm
      · rcases Finset.mem_image.mp he₁ with ⟨e₁', he₁', rfl⟩
        rcases Finset.mem_image.mp he₂ with ⟨e₂', he₂', rfl⟩
        rcases Sym2.mem_map.mp hz₁ with ⟨x₁, hx₁, rfl⟩
        rcases Sym2.mem_map.mp hz₂ with ⟨x₂, hx₂, hxeq⟩
        exact hMR.1.2 e₁' he₁' e₂' he₂' (fun h => hne (congrArg _ h)) x₁ hx₁ ((Subtype.ext hxeq.symm) ▸ hx₂)
    obtain ⟨u, huc, huesc⟩ := odd_comp_has_escape G Afin hMG c hodd
    rcases huesc with hun | ⟨s, hs, hus⟩
    · rcases hMR.2 ⟨u.1, hcR u huc⟩ with ⟨e', he', hue'⟩
      exact hun ⟨e'.map Subtype.val, Finset.mem_image_of_mem _ he',
        Sym2.mem_map.mpr ⟨⟨u.1, hcR u huc⟩, hue', rfl⟩⟩
    · rcases Finset.mem_image.mp hus with ⟨e', _, heq⟩
      rcases Sym2.mem_map.mp (heq ▸ Sym2.mem_mk_right _ _) with ⟨x, _, hxs⟩
      exact x.2.2 (hxs.symm ▸ (Finset.mem_filter.mp hs).2)
  have hR_no_A : ∀ r ∈ R, ∀ a ∈ A, s(r, a) ∉ M := by
    intro r hr a ha hra
    let hrA : r ∉ Afin := fun h => hr.2 (Finset.mem_filter.mp h).2
    let c := F.connectedComponentMk ⟨r, hrA⟩
    have h0 := hEven_zero c (hR_even_comp r hr)
    have hmem : (⟨r, hrA⟩ : {x : V | x ∉ Afin}) ∈
        Finset.univ.filter (fun w : {x : V | x ∉ Afin} =>
          w ∈ c.supp ∧ (¬ matchingSaturates M w.1 ∨ ∃ s ∈ Afin, s(w.1, s) ∈ M)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl,
        Or.inr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, hra⟩⟩
    exact (Finset.card_pos.mpr ⟨_, hmem⟩).ne' h0
  refine ⟨hnotE_sat, ?_, ?_, ?_⟩
  · intro r hr
    rcases (matching_mem_iff_exists_partner G hM.1 r).mp (hnotE_sat r hr.1) with ⟨r', hrr'⟩
    have hr'_notE : r' ∉ E := fun h => hnoER r' h r hr (hM.1.1 _ hrr').symm
    have hr'_notA : r' ∉ A := fun h => hR_no_A r hr r' h hrr'
    exact ⟨r', ⟨hr'_notE, hr'_notA⟩, hrr'⟩
  · intro a ha
    rcases hA_to_out a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩) with ⟨v, hvAfin, hav⟩
    have hv_notA : v ∉ A := fun h => hvAfin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    by_cases hvE : v ∈ E
    · exact ⟨v, hvE, hav⟩
    · exact (hR_no_A v ⟨hvE, hv_notA⟩ a ha (by rwa [Sym2.eq_swap])).elim
  · intro c
    let ι : (G.induce E) →g F :=
      { toFun := fun x => ⟨x.1, fun h => (Finset.mem_filter.mp h).2.1 x.2⟩
        map_rel' := fun h => h }
    let cF := c.map ι
    have hE_all : ∀ w : {v : V | v ∉ Afin}, w ∈ cF.supp → w.1 ∈ E := by
      intro w hw
      obtain ⟨y, hy⟩ := c.nonempty_supp
      have hyF : ι y ∈ cF.supp := by change F.connectedComponentMk (ι y) = c.map ι; rw [← hy]; rfl
      rcases SimpleGraph.ConnectedComponent.exact (hyF.trans hw.symm) with ⟨p⟩
      have hwalk : ∀ {x z : {u : V | u ∉ Afin}} (q : F.Walk x z), x.1 ∈ E → z.1 ∈ E := by
        intro x z q
        induction q with
        | nil => exact id
        | @cons u1 u2 _ hadj _ ih =>
          intro hxE
          have hyE : u2.1 ∈ E := by
            by_contra hy_notE
            have hy_notA : u2.1 ∉ A := fun h => u2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            exact hnoER u1.1 hxE u2.1 ⟨hy_notE, hy_notA⟩ hadj
          exact ih hyE
      exact hwalk p y.2
    have hsupp_iff : ∀ x : {v : V // v ∈ E}, x ∈ c.supp ↔ ι x ∈ cF.supp := by
      intro x
      constructor
      · intro hx; change F.connectedComponentMk (ι x) = c.map ι; rw [← hx]; rfl
      · intro hx
        obtain ⟨y, hy⟩ := c.nonempty_supp
        have hyF : ι y ∈ cF.supp := by change F.connectedComponentMk (ι y) = c.map ι; rw [← hy]; rfl
        rcases SimpleGraph.ConnectedComponent.exact (hyF.trans hx.symm) with ⟨p⟩
        have hlift : ∀ {u v : {z : V | z ∉ Afin}} (q : F.Walk u v) (hu : u.1 ∈ E),
            ∃ hv : v.1 ∈ E, (G.induce E).Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
          intro u v q
          induction q with
          | nil => intro hu; exact ⟨hu, SimpleGraph.Reachable.refl _⟩
          | @cons u1 u2 _ hadj _ ih =>
            intro hu
            have hvE : u2.1 ∈ E := by
              by_contra hv_notE
              have hv_notA : u2.1 ∉ A := fun h => u2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              exact hnoER u1.1 hu u2.1 ⟨hv_notE, hv_notA⟩ hadj
            rcases ih hvE with ⟨hwE, hr⟩
            have hadjE : (G.induce E).Adj ⟨u1.1, hu⟩ ⟨u2.1, hvE⟩ := hadj
            exact ⟨hwE, hadjE.reachable.trans hr⟩
        rcases hlift p y.2 with ⟨_, hr⟩
        change (G.induce E).connectedComponentMk x = c
        rw [← hy]; exact SimpleGraph.ConnectedComponent.sound hr.symm
    have hodd_cF : Odd cF.supp.ncard := by
      have hnc : c.supp.ncard = cF.supp.ncard := by
        rw [← card_subtype_eq_ncard, ← card_subtype_eq_ncard]
        exact Fintype.card_congr
          { toFun := fun x => ⟨ι x.1, (hsupp_iff x.1).mp x.2⟩
            invFun := fun w => ⟨⟨w.1.1, hE_all w.1 w.2⟩, (hsupp_iff _).mpr w.2⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
      rw [← hnc]; exact (hcomp_fc c).1
    have h1 := hOdd_one cF hodd_cF
    rw [← h1]
    refine Finset.card_bij (fun e _ => ι e) ?_ ?_ ?_
    · intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨hec, hcond⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsupp_iff e).mp hec, ?_⟩
      rcases hcond with hu | ⟨a, ha, hae⟩
      · exact Or.inl hu
      · exact Or.inr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, by rwa [Sym2.eq_swap]⟩
    · intro e₁ _ e₂ _ heq; exact Subtype.ext (congrArg (fun z : {v : V | v ∉ Afin} => z.1) heq)
    · intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨hwc, hcond⟩
      have hwE : w.1 ∈ E := hE_all w hwc
      refine ⟨⟨w.1, hwE⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsupp_iff ⟨w.1, hwE⟩).mpr hwc, ?_⟩,
        Subtype.ext rfl⟩
      rcases hcond with hu | ⟨a, ha, hwa⟩
      · exact Or.inl hu
      · exact Or.inr ⟨a, (Finset.mem_filter.mp ha).2, by rwa [Sym2.eq_swap]⟩

end GraphTheory

section TriangleFreeLights

variable {d : ℕ}

/-- For a finite boundary family `C ⊆ ∂K` with triangle-free compatibility graph `G`,
`m(C) = |C| - ν(G)`. -/
theorem minLights_eq_card_sub_maxMatchingSize (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C : Finset (Fin d → ℝ)}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hTF : IsTriangleFree (compatGraph K C)) :
    minLights K (C : Set (Fin d → ℝ)) = C.card - maxMatchingSize (compatGraph K C) := by
  let G := compatGraph K C
  obtain ⟨M, hM, hMc⟩ := exists_isMaximumMatching G
  have h2M : 2 * M.card ≤ C.card := by
    have := two_mul_card_le_of_matching G hM.1
    rwa [Fintype.card_coe] at this
  have hlight_pt : ∀ x ∈ frontier K, ∃ u : Fin d → ℝ, Illuminates K u x := by
    intro x hx
    obtain ⟨w, hw⟩ := hK.2.2
    have hne : w - x ≠ 0 := by
      intro h0
      have : w = x := sub_eq_zero.mp h0
      exact hx.2 (this ▸ hw)
    exact ⟨w - x, hne, 1, one_pos, by simpa using hw⟩
  -- Upper bound: `minLights K C ≤ C.card - M.card`
  have hle : minLights K (C : Set (Fin d → ℝ)) ≤ C.card - maxMatchingSize G := by
    have hedge_dir : ∀ e ∈ M, ∃ u : Fin d → ℝ, ∀ x : C, x ∈ e → Illuminates K u x.1 := by
      intro e he
      have hedge := hM.1.1 e he
      induction e using Sym2.ind with
      | _ a b =>
        rcases hedge.2 with ⟨u, hua, hub⟩
        refine ⟨u, fun x hx => ?_⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact hua
        · exact hub
    let U1 : Finset (Fin d → ℝ) := M.image (fun e => if h : e ∈ M then (hedge_dir e h).choose else 0)
    let Unsat : Finset C := Finset.univ.filter (fun x : C => ¬ matchingSaturates M x)
    let U2 : Finset (Fin d → ℝ) := Unsat.image (fun x => (hlight_pt x.1 (hC x.2)).choose)
    have hUnsat_card : Unsat.card = C.card - 2 * M.card := by
      have hd_s : Disjoint (Finset.univ.filter (fun x : C => matchingSaturates M x)) Unsat := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hu_s : Finset.univ.filter (fun x : C => matchingSaturates M x) ∪ Unsat = Finset.univ := by
        ext x; simp [Unsat, em]
      have hc := Finset.card_union_of_disjoint hd_s
      rw [hu_s, Finset.card_univ, Fintype.card_coe, card_saturated_eq_two_mul G hM.1] at hc
      omega
    have hU_card : (U1 ∪ U2).card ≤ C.card - maxMatchingSize G := by
      calc (U1 ∪ U2).card ≤ U1.card + U2.card := Finset.card_union_le _ _
        _ ≤ M.card + Unsat.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = C.card - maxMatchingSize G := by omega
    have hU_lit : IlluminatesSet K (U1 ∪ U2) (C : Set (Fin d → ℝ)) := by
      intro x hx
      let xC : C := ⟨x, Finset.mem_coe.mp hx⟩
      by_cases hsat : matchingSaturates M xC
      · rcases hsat with ⟨e, heM, hxe⟩
        refine ⟨if h : e ∈ M then (hedge_dir e h).choose else 0,
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ heM), ?_⟩
        rw [dif_pos heM]
        exact (hedge_dir e heM).choose_spec xC hxe
      · have hxU : xC ∈ Unsat := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsat⟩
        exact ⟨(hlight_pt x (hC xC.2)).choose,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxU),
          (hlight_pt x (hC xC.2)).choose_spec⟩
    exact Nat.sInf_le ⟨U1 ∪ U2, hU_card, hU_lit⟩
  -- Lower bound: for every illuminating `U`, `C.card - maxMatchingSize G ≤ U.card`
  have hge : C.card - maxMatchingSize G ≤ minLights K (C : Set (Fin d → ℝ)) := by
    have hne : {n : ℕ | ∃ U : Finset (Fin d → ℝ), U.card ≤ n ∧ IlluminatesSet K U (C : Set (Fin d → ℝ))}.Nonempty := by
      let U0 : Finset (Fin d → ℝ) := C.attach.image (fun x => (hlight_pt x.1 (hC x.2)).choose)
      exact ⟨U0.card, U0, le_rfl, fun x hx =>
        ⟨(hlight_pt x (hC hx)).choose, Finset.mem_image_of_mem _ (Finset.mem_attach C ⟨x, hx⟩),
          (hlight_pt x (hC hx)).choose_spec⟩⟩
    refine le_csInf hne ?_
    rintro n ⟨U, hUcard, hUlit⟩
    -- Assign each `x : C` to a light `f x ∈ U` illuminating `x`
    have hpick : ∀ x : C, ∃ u ∈ U, Illuminates K u x.1 := fun x => hUlit x.1 x.2
    let f : C → Fin d → ℝ := fun x => (hpick x).choose
    have hf_mem : ∀ x : C, f x ∈ U := fun x => (hpick x).choose_spec.1
    have hf_lit : ∀ x : C, Illuminates K (f x) x.1 := fun x => (hpick x).choose_spec.2
    let fiber : (Fin d → ℝ) → Finset C := fun u => Finset.univ.filter (fun x : C => f x = u)
    -- Every fiber has cardinality ≤ 2 by triangle-freeness!
    have hfib_le2 : ∀ u ∈ U, (fiber u).card ≤ 2 := by
      intro u _
      by_contra hgt
      have h3 : 2 < (fiber u).card := by omega
      rcases Finset.two_lt_card.mp h3 with ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
      have hfa : f a = u := (Finset.mem_filter.mp ha).2
      have hfb : f b = u := (Finset.mem_filter.mp hb).2
      have hfc : f c = u := (Finset.mem_filter.mp hc).2
      have hcomp_ab : G.Adj a b := ⟨fun h => hab (Subtype.ext h), u, hfa ▸ hf_lit a, hfb ▸ hf_lit b⟩
      have hcomp_bc : G.Adj b c := ⟨fun h => hbc (Subtype.ext h), u, hfb ▸ hf_lit b, hfc ▸ hf_lit c⟩
      have hcomp_ac : G.Adj a c := ⟨fun h => hac (Subtype.ext h), u, hfa ▸ hf_lit a, hfc ▸ hf_lit c⟩
      exact hTF a b c hcomp_ab hcomp_bc hcomp_ac
    let U2 : Finset (Fin d → ℝ) := U.filter (fun u => (fiber u).card = 2)
    have hU2_pair : ∀ u ∈ U2, ∃ a b : C, a ≠ b ∧ fiber u = {a, b} := fun u hu =>
      Finset.card_eq_two.mp (Finset.mem_filter.mp hu).2
    -- Build matching `MU` directly via `U2.attach` to avoid dummy values!
    let eOf : U2 → Sym2 C := fun u =>
      s((hU2_pair u.1 u.2).choose, (hU2_pair u.1 u.2).choose_spec.choose)
    have heOf_fib : ∀ (u : U2) (x : C), x ∈ eOf u ↔ x ∈ fiber u.1 := by
      intro u x
      have hspec := (hU2_pair u.1 u.2).choose_spec.choose_spec
      let a := (hU2_pair u.1 u.2).choose
      let b := (hU2_pair u.1 u.2).choose_spec.choose
      have hfib : fiber u.1 = {a, b} := hspec.2
      change x ∈ s(a, b) ↔ x ∈ fiber u.1
      rw [Sym2.mem_iff, hfib, Finset.mem_insert, Finset.mem_singleton]
    have heOf_inj : Function.Injective eOf := by
      intro u₁ u₂ heq
      have ha1 : (hU2_pair u₁.1 u₁.2).choose ∈ eOf u₁ := Sym2.mem_mk_left _ _
      have hf1 : f (hU2_pair u₁.1 u₁.2).choose = u₁.1 :=
        (Finset.mem_filter.mp ((heOf_fib u₁ _).mp ha1)).2
      have hf2 : f (hU2_pair u₁.1 u₁.2).choose = u₂.1 :=
        (Finset.mem_filter.mp ((heOf_fib u₂ _).mp (heq ▸ ha1))).2
      exact Subtype.ext (hf1.symm.trans hf2)
    let MU : Finset (Sym2 C) := U2.attach.image eOf
    have hMU_match : IsGraphMatching G MU := by
      refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne x hx₁ hx₂ => ?_⟩
      · rcases Finset.mem_image.mp he with ⟨u, _, rfl⟩
        have hspec := (hU2_pair u.1 u.2).choose_spec.choose_spec
        let a := (hU2_pair u.1 u.2).choose
        let b := (hU2_pair u.1 u.2).choose_spec.choose
        have hfa : f a = u.1 := (Finset.mem_filter.mp ((heOf_fib u a).mp (Sym2.mem_mk_left _ _))).2
        have hfb : f b = u.1 := (Finset.mem_filter.mp ((heOf_fib u b).mp (Sym2.mem_mk_right _ _))).2
        have hlita : Illuminates K u.1 a.1 := by have := hf_lit a; rwa [hfa] at this
        have hlitb : Illuminates K u.1 b.1 := by have := hf_lit b; rwa [hfb] at this
        exact ⟨fun h => hspec.1 (Subtype.ext h), u.1, hlita, hlitb⟩
      · rcases Finset.mem_image.mp he₁ with ⟨u₁, _, rfl⟩
        rcases Finset.mem_image.mp he₂ with ⟨u₂, _, rfl⟩
        have hf1 : f x = u₁.1 := (Finset.mem_filter.mp ((heOf_fib u₁ x).mp hx₁)).2
        have hf2 : f x = u₂.1 := (Finset.mem_filter.mp ((heOf_fib u₂ x).mp hx₂)).2
        exact hne (congrArg eOf (Subtype.ext (hf1.symm.trans hf2)))
    have hMU_card : MU.card = U2.card := by
      rw [Finset.card_image_of_injective _ heOf_inj, Finset.card_attach]
    have hU2_le : U2.card ≤ maxMatchingSize G := by
      rw [← hMc, ← hMU_card]; exact hM.2 MU hMU_match
    -- Sum fiber sizes over `U`!
    have hC_eq_sum : C.card = ∑ u ∈ U, (fiber u).card := by
      have hbi : (Finset.univ : Finset C) = U.biUnion fiber := by
        ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, fiber, Finset.mem_filter, true_and, true_iff]
        exact ⟨f x, hf_mem x, rfl⟩
      have hcard := congrArg Finset.card hbi
      rw [Finset.card_univ, Fintype.card_coe, Finset.card_biUnion (fun u₁ _ u₂ _ hne => by
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))] at hcard
      exact hcard
    have hsum_le : ∑ u ∈ U, (fiber u).card ≤ U.card + U2.card := by
      have hpt : ∀ u ∈ U, (fiber u).card ≤ 1 + if (fiber u).card = 2 then 1 else 0 := by
        intro u hu
        have h2 := hfib_le2 u hu
        split_ifs <;> omega
      calc ∑ u ∈ U, (fiber u).card
          ≤ ∑ u ∈ U, (1 + if (fiber u).card = 2 then 1 else 0) := Finset.sum_le_sum hpt
        _ = (∑ _ ∈ U, 1) + (∑ u ∈ U, if (fiber u).card = 2 then 1 else 0) := Finset.sum_add_distrib
        _ = U.card + U2.card := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id]
    omega
  exact le_antisymm hle hge

end TriangleFreeLights

end HadwigerCommonVertex.GallaiEdmonds
