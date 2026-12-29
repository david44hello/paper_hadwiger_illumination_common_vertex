-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerCommonVertex.Basic
import Mathlib.Tactic

open MeasureTheory Set Finset
open scoped Pointwise Classical

@[expose] public section

namespace HadwigerCommonVertex.MidpointRoles

variable {d : ℕ}

set_option maxHeartbeats 1200000

noncomputable def activeOutputsGen (K : Set (Fin d → ℝ))
    (Q A F : Finset (Fin d → ℝ)) : Finset (Fin d → ℝ) :=
  ((F ×ˢ A).filter (fun p => p.2 ∈ activeSet K Q A p.1)).image (fun p => p.1 + p.2)

def shiftArrow (K : Set (Fin d → ℝ)) (Q A F : Finset (Fin d → ℝ))
    (t j i : Fin d → ℝ) : Prop :=
  i ∈ activeSet K Q A t ∧ j ∈ activeSet K Q A t ∧ i ≠ j ∧
  ∃ s ∈ F, j ∈ activeSet K Q A s ∧ t + i = s + j

private abbrev Pt (d : ℕ) := Fin d → ℝ

section Geometry

variable {K : Set (Fin d → ℝ)} {Q A F : Finset (Fin d → ℝ)}

private theorem compat_symm {x y : Pt d} (h : AreCompatible K x y) :
    AreCompatible K y x := by
  obtain ⟨hne, u, hx, hy⟩ := h
  exact ⟨hne.symm, u, hy, hx⟩

private theorem boundary_mem (hK : IsConvexBody K) {x : Pt d}
    (hx : x ∈ frontier K) : x ∈ K :=
  (isConvexBody_iff_nt.mp hK).frontier_subset hx

private theorem mem_active_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {Q A : Finset E} {t i : E} :
    i ∈ activeSet K Q A t ↔ i ∈ A ∧ i ∉ inactiveSet K Q A t := by
  unfold activeSet
  exact Finset.mem_sdiff

private theorem active_mem {t i : Pt d} (hi : i ∈ activeSet K Q A t) :
    i ∈ A := by
  exact (mem_active_iff.mp hi).1

private theorem active_not_lit {t i q : Pt d} (hi : i ∈ activeSet K Q A t)
    (hq : q ∈ Q) : ¬ Illuminates K (t - q) i := by
  intro hl
  have ha := active_mem hi
  apply (mem_active_iff.mp hi).2
  exact Finset.mem_filter.mpr ⟨ha, q, hq, hl⟩

private theorem mix_mem (hK : IsConvexBody K) {x k : Pt d}
    (hx : x ∈ interior K) (hk : k ∈ K) {c : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1) :
    k + c • (x - k) ∈ interior K := by
  have h : k + (1 : ℝ) • (x - k) ∈ interior K := by
    rw [one_smul, show k + (x - k) = x by abel]
    exact hx
  exact HadwigerNoTriple.Illuminates.mono hK.1 hk one_pos h hc hc'

private theorem lit_of_step {x v : Pt d} (hx : x ∈ frontier K)
    (h : x + v ∈ interior K) : Illuminates K v x := by
  refine ⟨?_, 1, one_pos, ?_⟩
  · intro he
    rw [he, add_zero] at h
    exact hx.2 h
  · simpa only [one_smul] using h

private theorem lit_self {t y : Pt d} (ht : t ∈ interior K)
    (hy : y ∈ frontier K) : Illuminates K (t - y) y := by
  apply lit_of_step hy
  rw [show y + (t - y) = t by abel]
  exact ht

private theorem lit_translate (hK : IsConvexBody K) {p a v : Pt d}
    (hp : p ∈ frontier K) (ha : a ∈ K) (hv : Illuminates K v p)
    {r : ℝ} (hr : 0 ≤ r) :
    Illuminates K (v + r • (a - p)) p := by
  obtain ⟨_, ε, hε, hεv⟩ := hv
  have hden : 0 < 1 + ε * r := by positivity
  have hc : 0 < 1 / (1 + ε * r) := by positivity
  have hc' : 1 / (1 + ε * r) ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_nonneg hε.le hr]
  have hm := mix_mem hK hεv ha hc hc'
  have he :
      p + (ε / (1 + ε * r)) • (v + r • (a - p)) =
        a + (1 / (1 + ε * r)) • ((p + ε • v) - a) := by
    funext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp <;> ring
  rw [← he] at hm
  refine ⟨?_, ε / (1 + ε * r), by positivity, hm⟩
  intro hz
  rw [hz, smul_zero, add_zero] at hm
  exact hp.2 hm

private theorem collision_compat (hK : IsConvexBody K)
    {t s i j : Pt d} (ht : t ∈ interior K) (hs : s ∈ interior K)
    (hi : i ∈ frontier K) (hj : j ∈ frontier K)
    (hne : i ≠ j) (he : t + i = s + j) : AreCompatible K i j := by
  apply (areCompatible_iff_inter_interior_nonempty hK hi hj hne).mpr
  refine ⟨t + i, ?_, ?_⟩
  · exact Set.mem_add.mpr ⟨t, ht, i, Set.mem_singleton i, rfl⟩
  · exact Set.mem_add.mpr ⟨s, hs, j, Set.mem_singleton j, he.symm⟩

private theorem blocker_one (hK : IsConvexBody K)
    {i j q : Pt d} (hi : i ∈ frontier K) (hj : j ∈ frontier K)
    (hq : q ∈ frontier K) (hqi : q ≠ i)
    (hij : AreCompatible K i j) (hblk : i + j - q ∈ K) :
    AreCompatible K q i := by
  obtain ⟨x, hx, hx'⟩ :=
    (areCompatible_iff_inter_interior_nonempty hK hi hj hij.1).mp hij
  obtain ⟨u, hu, i', hi', hui⟩ := Set.mem_add.mp hx
  obtain ⟨v, hv, j', hj', hvj⟩ := Set.mem_add.mp hx'
  have ei : i' = i := Set.mem_singleton_iff.mp hi'
  have ej : j' = j := Set.mem_singleton_iff.mp hj'
  subst i'
  subst j'
  have he : v = u + i - j := eq_sub_iff_add_eq.mpr (hvj.trans hui.symm)
  have h₁ := mix_mem hK hv hblk (c := 1 / 2) (by norm_num) (by norm_num)
  have h₂ := mix_mem hK hu (boundary_mem hK hq) (c := 1 / 2)
    (by norm_num) (by norm_num)
  apply collision_compat hK h₁ h₂ hq hi hqi
  rw [he]
  funext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem transfer_active (hK : IsConvexBody K)
    (hA : (A : Set (Pt d)) ⊆ frontier K)
    {t s i j : Pt d} (hi : i ∈ A) (hj : j ∈ activeSet K Q A s)
    (he : t + i = s + j) : j ∈ activeSet K Q A t := by
  have hjA := active_mem hj
  refine mem_active_iff.mpr ⟨hjA, ?_⟩
  intro h
  obtain ⟨_, q, hq, hl⟩ := Finset.mem_filter.mp h
  apply active_not_lit hj hq
  have hshift := lit_translate hK (hA hjA) (boundary_mem hK (hA hi))
    hl (r := 1) zero_le_one
  have hs : s = t + i - j := eq_sub_iff_add_eq.mpr he.symm
  have hv : s - q = t - q + (1 : ℝ) • (i - j) := by
    rw [hs, one_smul]
    abel
  rw [hv]
  exact hshift

private theorem triangle (hTF : IsTriangleFree (compatGraph K A))
    {a b c : Pt d} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : AreCompatible K a b) (hbc : AreCompatible K b c)
    (hac : AreCompatible K a c) : False :=
  hTF ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hbc hac

private theorem unique_lit (hA : (A : Set (Pt d)) ⊆ frontier K)
    (hTF : IsTriangleFree (compatGraph K A))
    {u y p p' : Pt d} (hu : u ∈ interior K)
    (hy : y ∈ A) (hp : p ∈ A) (hp' : p' ∈ A)
    (hyp : y ≠ p) (hyp' : y ≠ p')
    (hl : Illuminates K (u - y) p) (hl' : Illuminates K (u - y) p') :
    p = p' := by
  by_contra hne
  have hy' := lit_self hu (hA hy)
  exact triangle hTF hp hy hp'
    ⟨hyp.symm, u - y, hl, hy'⟩
    ⟨hyp', u - y, hy', hl'⟩
    ⟨hne, u - y, hl, hl'⟩

private theorem arrow_location {t a b : Pt d}
    (h : shiftArrow K Q A F t a b) : t + b - a ∈ F := by
  obtain ⟨s, hs, _, he⟩ := h.2.2.2
  rw [he, add_sub_cancel_right]
  exact hs

private theorem arrow_light (hA : (A : Set (Pt d)) ⊆ frontier K)
    (hF : (F : Set (Pt d)) ⊆ interior K)
    {t a b : Pt d} (h : shiftArrow K Q A F t a b) :
    Illuminates K (t - a) b := by
  apply lit_of_step (hA (active_mem h.1))
  have he : b + (t - a) = t + b - a := by abel
  rw [he]
  exact hF (arrow_location h)

private theorem arrow_reverse (hK : IsConvexBody K)
    (hA : (A : Set (Pt d)) ⊆ frontier K)
    {t a b : Pt d} (ht : t ∈ F) (h : shiftArrow K Q A F t a b) :
    shiftArrow K Q A F (t + b - a) b a := by
  obtain ⟨hb, ha, hne, s, hs, has, he⟩ := h
  have hbs := transfer_active hK hA (active_mem has) hb he.symm
  have hs' : t + b - a = s := by rw [he, add_sub_cancel_right]
  rw [hs']
  exact ⟨has, hbs, hne.symm, t, ht, hb, he.symm⟩

private theorem card_le_two_of_three {α : Type*} (B : Finset α)
    (h : ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ B, p = q ∨ p = r ∨ q = r) :
    B.card ≤ 2 := by
  classical
  by_cases hB : B.Nonempty
  · obtain ⟨p, hp⟩ := hB
    by_cases hq : ∃ q ∈ B, q ≠ p
    · obtain ⟨q, hq, hne⟩ := hq
      have hsub : B ⊆ {p, q} := by
        intro r hr
        have hh := (h p hp q hq r hr).resolve_left hne.symm
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hh.imp Eq.symm Eq.symm
      exact (Finset.card_le_card hsub).trans (by simp [hne.symm])
    · have hsub : B ⊆ {p} := by
        intro r hr
        apply Finset.mem_singleton.mpr
        by_contra hn
        exact hq ⟨r, hr, hn⟩
      exact (Finset.card_le_card hsub).trans (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB]
    simp

private theorem pair_second_ne {p q : Pt d × Pt d}
    (hne : p ≠ q) (he : p.1 + p.2 = q.1 + q.2) :
    p.2 ≠ q.2 := by
  intro hs
  apply hne
  apply Prod.ext
  · rw [hs] at he
    exact add_right_cancel he
  · exact hs

end Geometry

theorem lemma_midpoint_blocker (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {i j q : Fin d → ℝ}
    (hi : i ∈ frontier K) (hj : j ∈ frontier K) (hq : q ∈ frontier K)
    (hqi : q ≠ i) (hqj : q ≠ j)
    (hij : AreCompatible K i j) (hblk : i + j - q ∈ K) :
    AreCompatible K q i ∧ AreCompatible K q j := by
  refine ⟨blocker_one hK hi hj hq hqi hij hblk, ?_⟩
  apply blocker_one hK hj hi hq hqj (compat_symm hij)
  simpa only [add_comm j i] using hblk

theorem lemma_midpoint_unblocked (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Q A : Finset (Fin d → ℝ)}
    (hQ : (Q : Set (Fin d → ℝ)) ⊆ frontier K)
    (hA : (A : Set (Fin d → ℝ)) ⊆ frontier K)
    {t s i j : Fin d → ℝ} (ht : t ∈ interior K) (hs : s ∈ interior K)
    (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j)
    (hjs : j ∈ activeSet K Q A s) (hcol : t + i = s + j) :
    AreCompatible K i j ∧ ∀ q ∈ Q, i + j - q ∉ K := by
  refine ⟨collision_compat hK ht hs (hA hi) (hA hj) hij hcol, ?_⟩
  intro q hq hblk
  apply active_not_lit hjs hq
  have hm := mix_mem hK ht hblk (c := 1 / 2) (by norm_num) (by norm_num)
  have hs' : s = t + i - j := eq_sub_iff_add_eq.mpr hcol.symm
  have he :
      j + (1 / 2 : ℝ) • (s - q) =
        i + j - q + (1 / 2 : ℝ) • (t - (i + j - q)) := by
    rw [hs']
    funext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, 1 / 2, by norm_num, he.symm ▸ hm⟩
  intro hz
  have hsq := sub_eq_zero.mp hz
  exact (hQ hq).2 (hsq ▸ hs)

theorem lemma_midpoint_digraph (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Q A F : Finset (Fin d → ℝ)}
    (hQ : (Q : Set (Fin d → ℝ)) ⊆ frontier K)
    (hA : (A : Set (Fin d → ℝ)) ⊆ frontier K)
    (hDisj : Disjoint Q A)
    (hTF : IsTriangleFree (compatGraph K A))
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K) :
    (∀ t ∈ F, ∀ i ∈ activeSet K Q A t, t + i ∉ interior K + (Q : Set (Fin d → ℝ))) ∧
    (∀ t ∈ F, ∀ s ∈ F, ∀ i ∈ activeSet K Q A t, ∀ j ∈ activeSet K Q A s,
      i ≠ j → t + i = s + j → j ∈ activeSet K Q A t ∧ i ∈ activeSet K Q A s) ∧
    (∀ x : Fin d → ℝ,
      ((F ×ˢ A).filter (fun p => p.2 ∈ activeSet K Q A p.1 ∧ p.1 + p.2 = x)).card ≤ 2) ∧
    (∀ t ∈ F, ∀ i j₁ j₂ : Fin d → ℝ,
      shiftArrow K Q A F t j₁ i → shiftArrow K Q A F t j₂ i → j₁ = j₂) ∧
    (∀ t ∈ F, ∀ j i₁ i₂ : Fin d → ℝ,
      shiftArrow K Q A F t j i₁ → shiftArrow K Q A F t j i₂ → i₁ = i₂) ∧
    (∀ t ∈ F, ∀ j i : Fin d → ℝ,
      shiftArrow K Q A F t j i → AreCompatible K j i ∧ ∀ q ∈ Q, j + i - q ∉ K) := by
  have hedge : ∀ t ∈ F, ∀ j i : Pt d,
      shiftArrow K Q A F t j i → AreCompatible K j i ∧ ∀ q ∈ Q, j + i - q ∉ K := by
    intro t ht j i h
    obtain ⟨hi, hj, hne, s, hs, hjs, he⟩ := h
    have hv := lemma_midpoint_unblocked hd hK hQ hA (hF ht) (hF hs)
      (active_mem hi) (active_mem hj) hne hjs he
    refine ⟨compat_symm hv.1, ?_⟩
    intro q hq
    rw [add_comm j i]
    exact hv.2 q hq
  refine ⟨?_, ?_, ?_, ?_, ?_, hedge⟩
  · intro t ht i hi hout
    obtain ⟨u, hu, q, hq, he⟩ := Set.mem_add.mp hout
    apply active_not_lit hi hq
    apply lit_of_step (hA (active_mem hi))
    have he' : i + (t - q) = u := by
      calc
        i + (t - q) = t + i - q := by abel
        _ = u := by rw [← he, add_sub_cancel_right]
    rw [he']
    exact hu
  · intro t ht s hs i hi j hj hne he
    exact ⟨transfer_active hK hA (active_mem hi) hj he,
      transfer_active hK hA (active_mem hj) hi he.symm⟩
  · intro x
    apply card_le_two_of_three
    intro p hp q hq r hr
    obtain ⟨hp₀, hp₁, hp₂⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq₀, hq₁, hq₂⟩ := Finset.mem_filter.mp hq
    obtain ⟨hr₀, hr₁, hr₂⟩ := Finset.mem_filter.mp hr
    obtain ⟨hpt, hpi⟩ := Finset.mem_product.mp hp₀
    obtain ⟨hqt, hqi⟩ := Finset.mem_product.mp hq₀
    obtain ⟨hrt, hri⟩ := Finset.mem_product.mp hr₀
    by_cases hpq : p = q
    · exact Or.inl hpq
    by_cases hpr : p = r
    · exact Or.inr (Or.inl hpr)
    by_cases hqr : q = r
    · exact Or.inr (Or.inr hqr)
    exfalso
    have epq := hp₂.trans hq₂.symm
    have epr := hp₂.trans hr₂.symm
    have eqr := hq₂.trans hr₂.symm
    exact triangle hTF hpi hqi hri
      (collision_compat hK (hF hpt) (hF hqt) (hA hpi) (hA hqi)
        (pair_second_ne hpq epq) epq)
      (collision_compat hK (hF hqt) (hF hrt) (hA hqi) (hA hri)
        (pair_second_ne hqr eqr) eqr)
      (collision_compat hK (hF hpt) (hF hrt) (hA hpi) (hA hri)
        (pair_second_ne hpr epr) epr)
  · intro t ht i j₁ j₂ h₁ h₂
    by_contra hne
    obtain ⟨s₁, hs₁, _, he₁⟩ := h₁.2.2.2
    obtain ⟨s₂, hs₂, _, he₂⟩ := h₂.2.2.2
    have hj₁ := active_mem h₁.2.1
    have hj₂ := active_mem h₂.2.1
    exact triangle hTF hj₁ (active_mem h₁.1) hj₂
      (hedge t ht j₁ i h₁).1
      (compat_symm (hedge t ht j₂ i h₂).1)
      (collision_compat hK (hF hs₁) (hF hs₂) (hA hj₁) (hA hj₂)
        hne (he₁.symm.trans he₂))
  · intro t ht j i₁ i₂ h₁ h₂
    exact unique_lit hA hTF (hF ht) (active_mem h₁.2.1)
      (active_mem h₁.1) (active_mem h₂.1)
      h₁.2.2.1.symm h₂.2.2.1.symm
      (arrow_light hA hF h₁) (arrow_light hA hF h₂)

def isPathStart (K : Set (Fin d → ℝ)) (Q A F : Finset (Fin d → ℝ))
    (t i : Fin d → ℝ) : Prop :=
  i ∈ activeSet K Q A t ∧ ∀ j, ¬ shiftArrow K Q A F t j i

def isPathEnd (K : Set (Fin d → ℝ)) (Q A F : Finset (Fin d → ℝ))
    (t i : Fin d → ℝ) : Prop :=
  i ∈ activeSet K Q A t ∧ ∀ j, ¬ shiftArrow K Q A F t i j

def isTwoVertexPath (K : Set (Fin d → ℝ)) (Q A F : Finset (Fin d → ℝ))
    (s b a : Fin d → ℝ) : Prop :=
  shiftArrow K Q A F s b a ∧
  (∀ y, ¬ shiftArrow K Q A F s y b) ∧
  (∀ y, ¬ shiftArrow K Q A F s a y)

noncomputable def numDirectedPaths (K : Set (Fin d → ℝ)) (Q A F : Finset (Fin d → ℝ))
    (t : Fin d → ℝ) : ℕ :=
  ((activeSet K Q A t).filter (fun i => isPathStart K Q A F t i)).card

private theorem sum_fiber_weights {α β : Type*} [DecidableEq β]
    (P : Finset α) (g : α → β)
    (w : α → ℕ)
    (hw : ∀ x ∈ P.image g, (∑ p ∈ P.filter (fun p => g p = x), w p) = 2) :
    2 * (P.image g).card = ∑ p ∈ P, w p := by
  classical
  calc
    2 * (P.image g).card = ∑ _x ∈ P.image g, (2 : ℕ) := by
      simp [mul_comm]
    _ = ∑ x ∈ P.image g, ∑ p ∈ P, if g p = x then w p else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← Finset.sum_filter]
      exact (hw x hx).symm
    _ = ∑ p ∈ P, w p := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      simp [Finset.mem_image_of_mem g hp]

theorem two_mul_activeOutputs_eq (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Q A F : Finset (Fin d → ℝ)}
    (hQ : (Q : Set (Fin d → ℝ)) ⊆ frontier K)
    (hA : (A : Set (Fin d → ℝ)) ⊆ frontier K)
    (hDisj : Disjoint Q A)
    (hTF : IsTriangleFree (compatGraph K A))
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K) :
    2 * (activeOutputsGen K Q A F).card =
      ∑ t ∈ F, ((activeSet K Q A t).card + numDirectedPaths K Q A F t) := by
  classical
  obtain ⟨_, hsym, hcard, _, _, _⟩ :=
    lemma_midpoint_digraph hd hK hQ hA hDisj hTF hF
  let P := (F ×ˢ A).filter (fun p => p.2 ∈ activeSet K Q A p.1)
  let g : Pt d × Pt d → Pt d := fun p => p.1 + p.2
  let w : Pt d × Pt d → ℕ :=
    fun p => 1 + if isPathStart K Q A F p.1 p.2 then 1 else 0
  have hnot : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → g p = g q →
      ¬ isPathStart K Q A F p.1 p.2 := by
    intro p hp q hq hne he hstart
    obtain ⟨hp₀, hp₁⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq₀, hq₁⟩ := Finset.mem_filter.mp hq
    have hpt := (Finset.mem_product.mp hp₀).1
    have hqt := (Finset.mem_product.mp hq₀).1
    have hi := pair_second_ne hne he
    have hj := (hsym p.1 hpt q.1 hqt p.2 hp₁ q.2 hq₁ hi he).1
    exact hstart.2 q.2 ⟨hp₁, hj, hi, q.1, hqt, hq₁, he⟩
  have hsum : 2 * (P.image g).card = ∑ p ∈ P, w p := by
    refine sum_fiber_weights P g w ?_
    intro x hx
    obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hx
    let B := P.filter (fun q => g q = x)
    have hpB : p ∈ B := Finset.mem_filter.mpr ⟨hp, hpx⟩
    have hB : B.card ≤ 2 := by
      refine le_trans (Finset.card_le_card ?_) (hcard x)
      intro q hq
      obtain ⟨hqP, hqx⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqFA, hqa⟩ := Finset.mem_filter.mp hqP
      exact Finset.mem_filter.mpr ⟨hqFA, hqa, hqx⟩
    change (∑ q ∈ B, w q) = 2
    by_cases hq : ∃ q ∈ B, q ≠ p
    · obtain ⟨q, hqB, hne⟩ := hq
      obtain ⟨hqP, hqx⟩ := Finset.mem_filter.mp hqB
      have he : g p = g q := hpx.trans hqx.symm
      have hn₁ := hnot p hp q hqP hne.symm he
      have hn₂ := hnot q hqP p hp hne he.symm
      have hsub : ({p, q} : Finset (Pt d × Pt d)) ⊆ B := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact hpB
        · exact hqB
      have heq : ({p, q} : Finset (Pt d × Pt d)) = B := by
        apply Finset.eq_of_subset_of_card_le hsub
        simpa [hne.symm] using hB
      rw [← heq]
      simp [w, hne.symm, hn₁, hn₂]
    · have honly : ∀ q ∈ B, q = p := by
        intro q hqB
        by_contra hn
        exact hq ⟨q, hqB, hn⟩
      have heq : B = {p} := by
        ext q
        rw [Finset.mem_singleton]
        exact ⟨honly q, fun h => h.symm ▸ hpB⟩
      have hstart : isPathStart K Q A F p.1 p.2 := by
        refine ⟨(Finset.mem_filter.mp hp).2, ?_⟩
        intro j hj
        obtain ⟨s, hs, hjs, he⟩ := hj.2.2.2
        have hsP : (s, j) ∈ P :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hs, active_mem hjs⟩, hjs⟩
        have hsB : (s, j) ∈ B :=
          Finset.mem_filter.mpr ⟨hsP, he.symm.trans hpx⟩
        have he' := congrArg Prod.snd (honly (s, j) hsB)
        exact hj.2.2.1 he'.symm
      rw [heq]
      simp [w, hstart]
  change 2 * (P.image g).card = _
  rw [hsum]
  dsimp only [P]
  rw [Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro t ht
  change (∑ i ∈ A, if i ∈ activeSet K Q A t then w (t, i) else 0) = _
  rw [← Finset.sum_filter]
  have hset : A.filter (fun i => i ∈ activeSet K Q A t) = activeSet K Q A t := by
    ext i
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨active_mem h, h⟩⟩
  rw [hset]
  simp only [w, Finset.sum_add_distrib]
  rw [← Finset.sum_filter]
  simp [numDirectedPaths]

abbrev Role (d : ℕ) := (Fin d → ℝ) × Bool

def hasRole (K : Set (Fin d → ℝ)) (Q A F : Finset (Fin d → ℝ))
    (u : Fin d → ℝ) (r : Role d) : Prop :=
  r.1 ∈ A ∧
    (r.1 ∈ inactiveSet K Q A u ∨
      if r.2 then isPathStart K Q A F u r.1 else isPathEnd K Q A F u r.1)

def isSelectableArrow (K : Set (Fin d → ℝ)) (Q A F : Finset (Fin d → ℝ))
    (t a b : Fin d → ℝ) : Prop :=
  t ∈ F ∧ shiftArrow K Q A F t a b ∧
  (∃ x, x ≠ b ∧ shiftArrow K Q A F t x a) ∧
  (∃ z, z ≠ a ∧ shiftArrow K Q A F t b z)

structure RolesAssignment (K : Set (Fin d → ℝ)) (Q A F : Finset (Fin d → ℝ))
    (S : Finset ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ))) where
  termS : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ)
  termL : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) → ℕ
  extRole : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) → Role d
  term_spec : ∀ e ∈ S,
    1 ≤ termL e ∧
    termS e ∈ F ∧
    termS e = e.1 + (termL e : ℝ) • (e.2.2 - e.2.1) ∧
    shiftArrow K Q A F (termS e) e.2.2 e.2.1 ∧
    ¬ shiftArrow K Q A F (termS e) e.2.1 e.2.2
  charge_inj : ∀ e₁ ∈ S, ∀ e₂ ∈ S,
    isTwoVertexPath K Q A F (termS e₁) e₁.2.2 e₁.2.1 →
    isTwoVertexPath K Q A F (termS e₂) e₂.2.2 e₂.2.1 →
    termS e₁ = termS e₂ → e₁.2.2 = e₂.2.2 → e₁.2.1 = e₂.2.1 → e₁ = e₂
  ext_spec : ∀ e ∈ S, ¬ isTwoVertexPath K Q A F (termS e) e.2.2 e.2.1 →
    let t := e.1; let a := e.2.1; let b := e.2.2; let s := termS e
    let r := extRole e; let y := r.1
    y ∈ A ∧ y ≠ a ∧ y ≠ b ∧ hasRole K Q A F t r ∧
    if r.2 = false then
      shiftArrow K Q A F s y b ∧
      AreCompatible K y b ∧ (∀ q ∈ Q, y + b - q ∉ K) ∧
      Illuminates K (t - y) b
    else
      shiftArrow K Q A F s a y ∧
      AreCompatible K a y ∧ (∀ q ∈ Q, a + y - q ∉ K) ∧
      ∀ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ, (∃ w, IsNormalizedAffine K f a w) → 1 < f t + f y
  supp_spec : ∀ e ∈ S, isTwoVertexPath K Q A F (termS e) e.2.2 e.2.1 →
    let t := e.1; let a := e.2.1; let b := e.2.2; let s := termS e
    (∀ x, x ≠ b → shiftArrow K Q A F t x a →
      hasRole K Q A F s (x, false) ∧
      AreCompatible K x a ∧ (∀ q ∈ Q, x + a - q ∉ K) ∧
      Illuminates K (s - x) a) ∧
    (∀ z, z ≠ a → shiftArrow K Q A F t b z →
      hasRole K Q A F s (z, true) ∧
      AreCompatible K b z ∧ (∀ q ∈ Q, b + z - q ∉ K) ∧
      ∀ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ, (∃ w, IsNormalizedAffine K f b w) → 1 < f s + f z)
  ext_inj : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁.1 = e₂.1 →
    ¬ isTwoVertexPath K Q A F (termS e₁) e₁.2.2 e₁.2.1 →
    ¬ isTwoVertexPath K Q A F (termS e₂) e₂.2.2 e₂.2.1 →
    extRole e₁ = extRole e₂ → e₁ = e₂
  supp_disj_ext : ∀ u ∈ F,
    (∀ e₁ ∈ S, e₁.1 = u → ¬ isTwoVertexPath K Q A F (termS e₁) e₁.2.2 e₁.2.1 →
     ∀ e₂ ∈ S, termS e₂ = u → isTwoVertexPath K Q A F u e₂.2.2 e₂.2.1 →
       (∀ x, x ≠ e₂.2.2 → shiftArrow K Q A F e₂.1 x e₂.2.1 → extRole e₁ ≠ (x, false)) ∧
       (∀ z, z ≠ e₂.2.1 → shiftArrow K Q A F e₂.1 e₂.2.2 z → extRole e₁ ≠ (z, true))) ∧
    (∀ e₁ ∈ S, ∀ e₂ ∈ S, termS e₁ = u → termS e₂ = u →
      isTwoVertexPath K Q A F u e₁.2.2 e₁.2.1 →
      isTwoVertexPath K Q A F u e₂.2.2 e₂.2.1 →
      ((∃ x, x ≠ e₁.2.2 ∧ x ≠ e₂.2.2 ∧
        shiftArrow K Q A F e₁.1 x e₁.2.1 ∧ shiftArrow K Q A F e₂.1 x e₂.2.1) ∨
       (∃ z, z ≠ e₁.2.1 ∧ z ≠ e₂.2.1 ∧
        shiftArrow K Q A F e₁.1 e₁.2.2 z ∧ shiftArrow K Q A F e₂.1 e₂.2.2 z)) →
      e₁ = e₂)
  inactive_start_extra : ∀ u ∈ F, ∀ y ∈ inactiveSet K Q A u, ∀ p ∈ activeSet K Q A u,
    ((∃ e ∈ S, e.1 = u ∧ ¬ isTwoVertexPath K Q A F (termS e) e.2.2 e.2.1 ∧
        extRole e = (y, true) ∧ p = e.2.1) ∨
     (∃ e ∈ S, termS e = u ∧ isTwoVertexPath K Q A F u e.2.2 e.2.1 ∧
        shiftArrow K Q A F e.1 e.2.2 y ∧ y ≠ e.2.1 ∧ p = e.2.2)) →
    AreCompatible K y p ∧ (∀ q ∈ Q, y + p - q ∉ K) ∧
    u + y ∉ interior K + ((A.erase y : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ∧
    (u + y ∈ interior K + (Q : Set (Fin d → ℝ)) →
      ∃ q ∈ Q, u + y - q ∈ interior K ∧ AreCompatible K p q)

private abbrev Triple (d : ℕ) := Pt d × Pt d × Pt d

private structure ShiftFacts (K : Set (Pt d)) (Q A F : Finset (Pt d)) : Prop where
  body : IsConvexBody K
  front : (A : Set (Pt d)) ⊆ frontier K
  contacts : (Q : Set (Pt d)) ⊆ frontier K
  disj : Disjoint Q A
  free : IsTriangleFree (compatGraph K A)
  samples : (F : Set (Pt d)) ⊆ interior K
  incoming : ∀ t ∈ F, ∀ i j₁ j₂,
    shiftArrow K Q A F t j₁ i → shiftArrow K Q A F t j₂ i → j₁ = j₂
  outgoing : ∀ t ∈ F, ∀ j i₁ i₂,
    shiftArrow K Q A F t j i₁ → shiftArrow K Q A F t j i₂ → i₁ = i₂
  edge : ∀ t ∈ F, ∀ j i,
    shiftArrow K Q A F t j i → AreCompatible K j i ∧ ∀ q ∈ Q, j + i - q ∉ K

private def Terminal (K : Set (Pt d)) (Q A F : Finset (Pt d))
    (t a b s : Pt d) (n : ℕ) : Prop :=
  1 ≤ n ∧ s ∈ F ∧ s = t + (n : ℝ) • (b - a) ∧
  shiftArrow K Q A F s b a ∧ ¬ shiftArrow K Q A F s a b ∧
  ∀ m : ℕ, m ≤ n → t + (m : ℝ) • (b - a) ∈ F

section TerminalReversal

variable {K : Set (Fin d → ℝ)} {Q A F : Finset (Fin d → ℝ)}

private theorem terminal_exists (G : ShiftFacts K Q A F)
    {t a b : Pt d} (h : isSelectableArrow K Q A F t a b) :
    ∃ s n, Terminal K Q A F t a b s n := by
  classical
  let g : ℕ → Pt d := fun n => t + (n : ℝ) • (b - a)
  have hg₀ : g 0 = t := by simp [g]
  have hg : ∀ n, g (n + 1) = g n + b - a := by
    intro n
    simp only [g, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    abel
  have hstep : ∀ n, shiftArrow K Q A F (g n) a b → g (n + 1) ∈ F := by
    intro n hn
    rw [hg]
    exact arrow_location hn
  have hinj : Function.Injective g := by
    intro m n he
    have hsm : (m : ℝ) • (b - a) = (n : ℝ) • (b - a) :=
      add_left_cancel he
    have hz : ((m : ℝ) - (n : ℝ)) • (b - a) = 0 := by
      rw [sub_smul, hsm, sub_self]
    have hne : b - a ≠ 0 := sub_ne_zero.mpr h.2.1.2.2.1
    have he' := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hne)
    exact_mod_cast he'
  have hex : ∃ n, ¬ shiftArrow K Q A F (g n) a b := by
    by_contra hn
    have hall : ∀ n, shiftArrow K Q A F (g n) a b := by
      intro n
      by_contra ha
      exact hn ⟨n, ha⟩
    have hmem : ∀ n, g n ∈ F := by
      intro n
      cases n with
      | zero => simpa only [hg₀] using h.1
      | succ n => exact hstep n (hall n)
    have hsub : (Finset.range (F.card + 1)).image g ⊆ F := by
      intro x hx
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
      exact hmem n
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hc
    omega
  let n := Nat.find hex
  have hn : ¬ shiftArrow K Q A F (g n) a b := Nat.find_spec hex
  have hmin : ∀ m, m < n → shiftArrow K Q A F (g m) a b := by
    intro m hm
    exact not_not.mp (Nat.find_min hex hm)
  have hnpos : 1 ≤ n := by
    by_contra hbad
    have hn₀ : n = 0 := by omega
    apply hn
    rw [hn₀, hg₀]
    exact h.2.1
  have hchain : ∀ m, m ≤ n → g m ∈ F := by
    intro m hm
    cases m with
    | zero => simpa only [hg₀] using h.1
    | succ m => exact hstep m (hmin m (by omega))
  have hrev : shiftArrow K Q A F (g n) b a := by
    have hprev := hmin (n - 1) (by omega)
    have hr := arrow_reverse G.body G.front (hchain (n - 1) (by omega)) hprev
    rw [← hg (n - 1), Nat.sub_add_cancel hnpos] at hr
    exact hr
  exact ⟨g n, n, hnpos, hchain n le_rfl, rfl, hrev, hn, hchain⟩

private theorem no_previous (G : ShiftFacts K Q A F)
    {t a b : Pt d} (h : isSelectableArrow K Q A F t a b) :
    t + a - b ∉ F := by
  intro hp
  obtain ⟨z, hza, hz⟩ := h.2.2.2
  have ha := active_mem h.2.1.2.1
  have hb := active_mem h.2.1.1
  have hl : Illuminates K (t - b) a := by
    apply lit_of_step (G.front ha)
    have he : a + (t - b) = t + a - b := by abel
    rw [he]
    exact G.samples hp
  exact hza (unique_lit G.front G.free (G.samples h.1) hb
    (active_mem hz.1) ha hz.2.2.1.symm h.2.1.2.2.1
    (arrow_light G.front G.samples hz) hl)

private theorem terminal_le (G : ShiftFacts K Q A F)
    {t₁ t₂ a b s : Pt d} {n₁ n₂ : ℕ}
    (h₂ : isSelectableArrow K Q A F t₂ a b)
    (r₁ : Terminal K Q A F t₁ a b s n₁)
    (r₂ : Terminal K Q A F t₂ a b s n₂) : n₁ ≤ n₂ := by
  by_contra hn
  let k := n₁ - (n₂ + 1)
  have hk : n₁ = k + n₂ + 1 := by dsimp [k]; omega
  have hmem := r₁.2.2.2.2.2 k (by dsimp [k]; omega)
  apply no_previous G h₂
  have he : t₂ + a - b = t₁ + (k : ℝ) • (b - a) := by
    calc
      t₂ + a - b =
          (t₂ + (n₂ : ℝ) • (b - a)) - (n₂ : ℝ) • (b - a) + a - b := by
            abel
      _ = s - (n₂ : ℝ) • (b - a) + a - b := by rw [← r₂.2.2.1]
      _ = t₁ + (k : ℝ) • (b - a) := by
        rw [r₁.2.2.1, hk]
        simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel
  rw [he]
  exact hmem

private theorem terminal_unique (G : ShiftFacts K Q A F)
    {t₁ t₂ a b s : Pt d} {n₁ n₂ : ℕ}
    (h₁ : isSelectableArrow K Q A F t₁ a b)
    (h₂ : isSelectableArrow K Q A F t₂ a b)
    (r₁ : Terminal K Q A F t₁ a b s n₁)
    (r₂ : Terminal K Q A F t₂ a b s n₂) : t₁ = t₂ := by
  have hn := le_antisymm (terminal_le G h₂ r₁ r₂) (terminal_le G h₁ r₂ r₁)
  have he := r₁.2.2.1.symm.trans r₂.2.2.1
  rw [hn] at he
  exact add_right_cancel he

end TerminalReversal

private def High (K : Set (Pt d)) (u y p : Pt d) : Prop :=
  ∀ f : Pt d →ᵃ[ℝ] ℝ, (∃ w, IsNormalizedAffine K f p w) → 1 < f u + f y

private def EndData (K : Set (Pt d)) (Q : Finset (Pt d))
    (u y p : Pt d) : Prop :=
  AreCompatible K y p ∧ (∀ q ∈ Q, y + p - q ∉ K) ∧ Illuminates K (u - y) p

private def StartData (K : Set (Pt d)) (Q : Finset (Pt d))
    (u y p : Pt d) : Prop :=
  AreCompatible K p y ∧ (∀ q ∈ Q, p + y - q ∉ K) ∧ High K u y p

private def Extension (K : Set (Pt d)) (Q A F : Finset (Pt d))
    (t a b s : Pt d) (r : Role d) : Prop :=
  r.1 ∈ A ∧ r.1 ≠ a ∧ r.1 ≠ b ∧ hasRole K Q A F t r ∧
  if r.2 = false then
    shiftArrow K Q A F s r.1 b ∧ EndData K Q t r.1 b
  else
    shiftArrow K Q A F s a r.1 ∧ StartData K Q t r.1 a

private def Suppression (K : Set (Pt d)) (Q A F : Finset (Pt d))
    (t a b s : Pt d) : Prop :=
  (∀ x, x ≠ b → shiftArrow K Q A F t x a →
    hasRole K Q A F s (x, false) ∧ EndData K Q s x a) ∧
  (∀ z, z ≠ a → shiftArrow K Q A F t b z →
    hasRole K Q A F s (z, true) ∧ StartData K Q s z b)

section RoleGeometry

variable {K : Set (Fin d → ℝ)} {Q A F : Finset (Fin d → ℝ)}

private theorem affine_add (f : Pt d →ᵃ[ℝ] ℝ) (v x : Pt d) :
    f (v + x) = f.linear v + f x := by
  exact f.map_vadd x v

private theorem affine_shift (f : Pt d →ᵃ[ℝ] ℝ) (x a b : Pt d) (l : ℝ) :
    f (x + l • (a - b)) = f x + l * (f a - f b) := by
  have he := affine_add f (a - b) b
  rw [sub_add_cancel] at he
  have hd : f.linear (a - b) = f a - f b := by linarith
  rw [add_comm x, affine_add, map_smul, smul_eq_mul, hd]
  ring

private theorem affine_sub (f : Pt d →ᵃ[ℝ] ℝ) (x y z : Pt d) :
    f (x + y - z) = f x + f y - f z := by
  simpa only [one_smul, one_mul, add_sub_assoc] using affine_shift f x y z 1

private theorem high_compatible (hK : IsConvexBody K)
    {u y p z : Pt d} (hp : p ∈ frontier K) (hz : z ∈ frontier K)
    (hne : p ≠ z) (hh : High K u y p) (hm : u + y - z ∈ interior K) :
    AreCompatible K p z := by
  by_contra hn
  obtain ⟨f, hf⟩ := exists_normalizedAffine_of_not_areCompatible hK hp hz hne hn
  have h₁ := hh f ⟨z, hf⟩
  have h₂ := (hf.2.1 _ hm).2
  rw [affine_sub, hf.2.2.2] at h₂
  linarith

private theorem high_of_move (hK : IsConvexBody K)
    {u v a b y : Pt d} {l : ℝ} (hl : 0 ≤ l)
    (he : u = v + l • (a - b)) (hb : b ∈ K)
    (hm : v + y - a ∈ interior K) : High K u y a := by
  intro f hf
  obtain ⟨w, hw⟩ := hf
  have h₁ := (hw.2.1 _ hm).1
  have h₂ := (hw.1 _ hb).2
  rw [affine_sub, hw.2.2.1] at h₁
  rw [he, affine_shift, hw.2.2.1]
  nlinarith [mul_nonneg hl (sub_nonneg.mpr h₂)]

private theorem end_role {u y : Pt d} (hy : y ∈ A)
    (hn : ∀ w, ¬ shiftArrow K Q A F u y w) :
    hasRole K Q A F u (y, false) := by
  refine ⟨hy, ?_⟩
  by_cases hi : y ∈ inactiveSet K Q A u
  · exact Or.inl hi
  · right
    change isPathEnd K Q A F u y
    exact ⟨mem_active_iff.mpr ⟨hy, hi⟩, hn⟩

private theorem start_role {u y : Pt d} (hy : y ∈ A)
    (hn : ∀ w, ¬ shiftArrow K Q A F u w y) :
    hasRole K Q A F u (y, true) := by
  refine ⟨hy, ?_⟩
  by_cases hi : y ∈ inactiveSet K Q A u
  · exact Or.inl hi
  · right
    change isPathStart K Q A F u y
    exact ⟨mem_active_iff.mpr ⟨hy, hi⟩, hn⟩

private theorem move_end (G : ShiftFacts K Q A F)
    {u v a b y : Pt d} {l : ℝ}
    (hu : u ∈ F) (hv : v ∈ F) (hl : 0 ≤ l)
    (he : u = v + l • (a - b))
    (hab : shiftArrow K Q A F u a b)
    (hya : y ≠ a) (hyb : shiftArrow K Q A F v y b) :
    hasRole K Q A F u (y, false) ∧ EndData K Q u y b := by
  have hy := active_mem hyb.2.1
  have ha := active_mem hab.2.1
  have hb := active_mem hab.1
  have hed := G.edge v hv y b hyb
  have hlight := lit_translate G.body (G.front hb)
    (boundary_mem G.body (G.front ha)) (arrow_light G.front G.samples hyb) hl
  have he' : u - y = v - y + l • (a - b) := by
    rw [he]
    abel
  rw [← he'] at hlight
  refine ⟨end_role hy ?_, hed.1, hed.2, hlight⟩
  intro w hw
  have hwb := unique_lit G.front G.free (G.samples hu) hy
    (active_mem hw.1) hb hw.2.2.1.symm hyb.2.2.1.symm
    (arrow_light G.front G.samples hw) hlight
  subst w
  exact hya (G.incoming u hu b y a hw hab)

private theorem move_start (G : ShiftFacts K Q A F)
    {u v a b y : Pt d} {l : ℝ}
    (hu : u ∈ F) (hv : v ∈ F) (hl : 0 ≤ l)
    (he : u = v + l • (a - b))
    (hab : shiftArrow K Q A F u a b)
    (hyb : y ≠ b) (hay : shiftArrow K Q A F v a y) :
    hasRole K Q A F u (y, true) ∧ StartData K Q u y a := by
  have hy := active_mem hay.1
  have ha := active_mem hab.2.1
  have hb := active_mem hab.1
  have hed := G.edge v hv a y hay
  have hh := high_of_move G.body hl he (boundary_mem G.body (G.front hb))
    (G.samples (arrow_location hay))
  refine ⟨start_role hy ?_, hed.1, hed.2, hh⟩
  intro w hw
  by_cases hwa : w = a
  · subst w
    exact hyb (G.outgoing u hu a y b hw hab)
  · have hwA := active_mem hw.2.1
    have haw := high_compatible G.body (G.front ha) (G.front hwA)
      (fun heq => hwa heq.symm) hh (G.samples (arrow_location hw))
    exact triangle G.free ha hy hwA hed.1
      (compat_symm (G.edge u hu w y hw).1) haw

private theorem extension_exists (G : ShiftFacts K Q A F)
    {t a b s : Pt d} {n : ℕ}
    (h : isSelectableArrow K Q A F t a b)
    (hr : Terminal K Q A F t a b s n)
    (hn : ¬ isTwoVertexPath K Q A F s b a) :
    ∃ r, Extension K Q A F t a b s r := by
  have hs := hr.2.1
  have hrev := hr.2.2.2.1
  have hstop := hr.2.2.2.2.1
  have hmove : t = s + (n : ℝ) • (a - b) := by
    rw [hr.2.2.1, show a - b = -(b - a) by abel, smul_neg]
    abel
  by_cases hin : ∃ y, shiftArrow K Q A F s y b
  · obtain ⟨y, hy⟩ := hin
    have hya : y ≠ a := by
      intro he
      subst y
      exact hstop hy
    have hm := move_end G h.1 hs (Nat.cast_nonneg n) hmove h.2.1 hya hy
    refine ⟨(y, false), active_mem hy.2.1, hya, hy.2.2.1.symm, hm.1, ?_⟩
    change shiftArrow K Q A F s y b ∧ EndData K Q t y b
    exact ⟨hy, hm.2⟩
  · have hout : ∃ y, shiftArrow K Q A F s a y := by
      by_contra hno
      apply hn
      exact ⟨hrev, fun y hy => hin ⟨y, hy⟩, fun y hy => hno ⟨y, hy⟩⟩
    obtain ⟨y, hy⟩ := hout
    have hyb : y ≠ b := by
      intro he
      subst y
      exact hstop hy
    have hm := move_start G h.1 hs (Nat.cast_nonneg n) hmove h.2.1 hyb hy
    refine ⟨(y, true), active_mem hy.1, hy.2.2.1, hyb, hm.1, ?_⟩
    change shiftArrow K Q A F s a y ∧ StartData K Q t y a
    exact ⟨hy, hm.2⟩

private theorem suppression_of_terminal (G : ShiftFacts K Q A F)
    {t a b s : Pt d} {n : ℕ}
    (h : isSelectableArrow K Q A F t a b)
    (hr : Terminal K Q A F t a b s n) :
    Suppression K Q A F t a b s := by
  have hs := hr.2.1
  have he := hr.2.2.1
  have hrev := hr.2.2.2.1
  constructor
  · intro x hxb hx
    exact move_end G hs h.1 (Nat.cast_nonneg n) he hrev hxb hx
  · intro z hza hz
    exact move_start G hs h.1 (Nat.cast_nonneg n) he hrev hza hz

private theorem extension_end {t a b s y : Pt d}
    (h : Extension K Q A F t a b s (y, false)) : EndData K Q t y b := by
  have hh : shiftArrow K Q A F s y b ∧ EndData K Q t y b := h.2.2.2.2
  exact hh.2

private theorem extension_start {t a b s y : Pt d}
    (h : Extension K Q A F t a b s (y, true)) : StartData K Q t y a := by
  have hh : shiftArrow K Q A F s a y ∧ StartData K Q t y a := h.2.2.2.2
  exact hh.2

private theorem same_end (G : ShiftFacts K Q A F)
    {u y p p' : Pt d} (hu : u ∈ F) (hy : y ∈ A)
    (hp : p ∈ A) (hp' : p' ∈ A)
    (h : EndData K Q u y p) (h' : EndData K Q u y p') :
    p = p' :=
  unique_lit G.front G.free (G.samples hu) hy hp hp'
    h.1.1 h'.1.1 h.2.2 h'.2.2

private theorem normalized_complement {f : Pt d →ᵃ[ℝ] ℝ} {p p' : Pt d}
    (hf : IsNormalizedAffine K f p p') :
    IsNormalizedAffine K (AffineMap.const ℝ (Pt d) (1 : ℝ) - f) p' p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    change 0 ≤ 1 - f x ∧ 1 - f x ≤ 1
    obtain ⟨h₁, h₂⟩ := hf.1 x hx
    constructor <;> linarith
  · intro x hx
    change 0 < 1 - f x ∧ 1 - f x < 1
    obtain ⟨h₁, h₂⟩ := hf.2.1 x hx
    constructor <;> linarith
  · change 1 - f p' = 1
    rw [hf.2.2.2, sub_zero]
  · change 1 - f p = 0
    rw [hf.2.2.1, sub_self]

private theorem same_start (G : ShiftFacts K Q A F)
    {u y p p' : Pt d} (hy : y ∈ A) (hp : p ∈ A) (hp' : p' ∈ A)
    (h : StartData K Q u y p) (h' : StartData K Q u y p') :
    p = p' := by
  by_contra hne
  have hn : ¬ AreCompatible K p p' := by
    intro hc
    exact triangle G.free hp hy hp' h.1 (compat_symm h'.1) hc
  obtain ⟨f, hf⟩ := exists_normalizedAffine_of_not_areCompatible G.body
    (G.front hp) (G.front hp') hne hn
  have h₁ := h.2.2 f ⟨p', hf⟩
  have h₂ := h'.2.2 _ ⟨p, normalized_complement hf⟩
  change 1 < (1 - f u) + (1 - f y) at h₂
  linarith

private theorem inactive_extra (G : ShiftFacts K Q A F)
    {u y p : Pt d} (hu : u ∈ F) (hy : y ∈ inactiveSet K Q A u)
    (hp : p ∈ activeSet K Q A u) (hd : StartData K Q u y p)
    (hout : ∃ v, shiftArrow K Q A F u p v) :
    AreCompatible K y p ∧ (∀ q ∈ Q, y + p - q ∉ K) ∧
    u + y ∉ interior K + ((A.erase y : Finset (Pt d)) : Set (Pt d)) ∧
    (u + y ∈ interior K + (Q : Set (Pt d)) →
      ∃ q ∈ Q, u + y - q ∈ interior K ∧ AreCompatible K p q) := by
  have hyA : y ∈ A := (Finset.mem_filter.mp hy).1
  have hpA := active_mem hp
  have hno : u + y - p ∉ interior K := by
    intro hm
    obtain ⟨v, hv⟩ := hout
    have hly : Illuminates K (u - p) y := by
      apply lit_of_step (G.front hyA)
      rw [show y + (u - p) = u + y - p by abel]
      exact hm
    have hveq := unique_lit G.front G.free (G.samples hu) hpA
      (active_mem hv.1) hyA hv.2.2.1.symm hd.1.1
      (arrow_light G.front G.samples hv) hly
    have hact := hv.1
    rw [hveq] at hact
    exact (mem_active_iff.mp hact).2 hy
  refine ⟨compat_symm hd.1, ?_, ?_, ?_⟩
  · intro q hq
    rw [add_comm y p]
    exact hd.2.1 q hq
  · intro hmem
    obtain ⟨t, ht, z, hz, he⟩ := Set.mem_add.mp hmem
    obtain ⟨hzy, hzA⟩ := Finset.mem_erase.mp hz
    have hm : u + y - z ∈ interior K := by
      rw [← he, add_sub_cancel_right]
      exact ht
    by_cases hzp : z = p
    · subst z
      exact hno hm
    · have hyz := collision_compat G.body (G.samples hu) ht
        (G.front hyA) (G.front hzA) hzy.symm he.symm
      have hpz := high_compatible G.body (G.front hpA) (G.front hzA)
        (fun heq => hzp heq.symm) hd.2.2 hm
      exact triangle G.free hpA hyA hzA hd.1 hyz hpz
  · intro hmem
    obtain ⟨t, ht, q, hq, he⟩ := Set.mem_add.mp hmem
    have hm : u + y - q ∈ interior K := by
      rw [← he, add_sub_cancel_right]
      exact ht
    have hpq : p ≠ q := by
      intro e
      subst q
      exact Finset.disjoint_left.mp G.disj hq hpA
    exact ⟨q, hq, hm, high_compatible G.body (G.front hpA)
      (G.contacts hq) hpq hd.2.2 hm⟩

end RoleGeometry

section AssignmentHelpers

variable {K : Set (Fin d → ℝ)} {Q A F : Finset (Fin d → ℝ)}
variable {S : Finset ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ))}
variable {s : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ)}
variable {n : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) → ℕ}
variable {r : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) → Role d}

private theorem charge_unique (G : ShiftFacts K Q A F)
    (hS : ∀ e ∈ S, isSelectableArrow K Q A F e.1 e.2.1 e.2.2)
    (hr : ∀ e ∈ S, Terminal K Q A F e.1 e.2.1 e.2.2 (s e) (n e))
    (e₁ : Triple d) (h₁ : e₁ ∈ S) (e₂ : Triple d) (h₂ : e₂ ∈ S)
    (hs : s e₁ = s e₂) (hb : e₁.2.2 = e₂.2.2) (ha : e₁.2.1 = e₂.2.1) :
    e₁ = e₂ := by
  obtain ⟨t₁, a₁, b₁⟩ := e₁
  obtain ⟨t₂, a₂, b₂⟩ := e₂
  change b₁ = b₂ at hb
  change a₁ = a₂ at ha
  subst b₂
  subst a₂
  have hr₁ := hr (t₁, a₁, b₁) h₁
  rw [hs] at hr₁
  have ht : t₁ = t₂ := terminal_unique G
    (t₁ := t₁) (t₂ := t₂) (a := a₁) (b := b₁)
    (s := s (t₂, a₁, b₁))
    (n₁ := n (t₁, a₁, b₁)) (n₂ := n (t₂, a₁, b₁))
    (hS (t₁, a₁, b₁) h₁) (hS (t₂, a₁, b₁) h₂)
    hr₁ (hr (t₂, a₁, b₁) h₂)
  rw [ht]

private theorem extensions_unique (G : ShiftFacts K Q A F)
    {e₁ e₂ : Triple d}
    (h₁ : isSelectableArrow K Q A F e₁.1 e₁.2.1 e₁.2.2)
    (h₂ : isSelectableArrow K Q A F e₂.1 e₂.2.1 e₂.2.2)
    (hr₁ : Extension K Q A F e₁.1 e₁.2.1 e₁.2.2 (s e₁) (r e₁))
    (hr₂ : Extension K Q A F e₂.1 e₂.2.1 e₂.2.2 (s e₂) (r e₂))
    (ht : e₁.1 = e₂.1) (he : r e₁ = r e₂) : e₁ = e₂ := by
  obtain ⟨y, c, hrc⟩ : ∃ y c, r e₁ = (y, c) :=
    ⟨(r e₁).1, (r e₁).2, rfl⟩
  have hrc' := he.symm.trans hrc
  have ha₁ := h₁.2.1
  have ha₂ := h₂.2.1
  rw [ht] at ha₁
  rw [hrc, ht] at hr₁
  rw [hrc'] at hr₂
  apply Prod.ext ht
  cases c with
  | false =>
    have hb := same_end G h₂.1 hr₁.1 (active_mem ha₁.1)
      (active_mem ha₂.1) (extension_end hr₁) (extension_end hr₂)
    have ha₁' := ha₁
    rw [hb] at ha₁'
    have ha := G.incoming _ h₂.1 _ _ _ ha₁' ha₂
    exact Prod.ext ha hb
  | true =>
    have ha := same_start G hr₁.1 (active_mem ha₁.2.1)
      (active_mem ha₂.2.1) (extension_start hr₁) (extension_start hr₂)
    have ha₁' := ha₁
    rw [ha] at ha₁'
    have hb := G.outgoing _ h₂.1 _ _ _ ha₁' ha₂
    exact Prod.ext ha hb

private theorem extension_suppression_disjoint (G : ShiftFacts K Q A F)
    {u : Pt d} (hu : u ∈ F) {e₁ e₂ : Triple d}
    (h₁ : isSelectableArrow K Q A F e₁.1 e₁.2.1 e₁.2.2)
    (hr₁ : Extension K Q A F e₁.1 e₁.2.1 e₁.2.2 (s e₁) (r e₁))
    (ht : e₁.1 = u)
    (hs₂ : Suppression K Q A F e₂.1 e₂.2.1 e₂.2.2 u)
    (hp₂ : isTwoVertexPath K Q A F u e₂.2.2 e₂.2.1) :
    (∀ x, x ≠ e₂.2.2 → shiftArrow K Q A F e₂.1 x e₂.2.1 →
      r e₁ ≠ (x, false)) ∧
    (∀ z, z ≠ e₂.2.1 → shiftArrow K Q A F e₂.1 e₂.2.2 z →
      r e₁ ≠ (z, true)) := by
  have hab := h₁.2.1
  rw [ht] at hr₁ hab
  constructor
  · intro x hxb hx he
    rw [he] at hr₁
    have hsup := (hs₂.1 x hxb hx).2
    have hb := same_end G hu hr₁.1 (active_mem hab.1)
      (active_mem hp₂.1.1) (extension_end hr₁) hsup
    obtain ⟨z, _, hz⟩ := h₁.2.2.2
    rw [ht, hb] at hz
    exact hp₂.2.2 z hz
  · intro z hza hz he
    rw [he] at hr₁
    have hsup := (hs₂.2 z hza hz).2
    have ha := same_start G hr₁.1 (active_mem hab.2.1)
      (active_mem hp₂.1.2.1) (extension_start hr₁) hsup
    obtain ⟨x, _, hx⟩ := h₁.2.2.1
    rw [ht, ha] at hx
    exact hp₂.2.1 x hx

private theorem suppression_targets (G : ShiftFacts K Q A F)
    {u : Pt d} (hu : u ∈ F) {e₁ e₂ : Triple d}
    (hs₁ : Suppression K Q A F e₁.1 e₁.2.1 e₁.2.2 u)
    (hs₂ : Suppression K Q A F e₂.1 e₂.2.1 e₂.2.2 u)
    (hp₁ : isTwoVertexPath K Q A F u e₁.2.2 e₁.2.1)
    (hp₂ : isTwoVertexPath K Q A F u e₂.2.2 e₂.2.1)
    (hc :
      (∃ x, x ≠ e₁.2.2 ∧ x ≠ e₂.2.2 ∧
        shiftArrow K Q A F e₁.1 x e₁.2.1 ∧ shiftArrow K Q A F e₂.1 x e₂.2.1) ∨
      (∃ z, z ≠ e₁.2.1 ∧ z ≠ e₂.2.1 ∧
        shiftArrow K Q A F e₁.1 e₁.2.2 z ∧ shiftArrow K Q A F e₂.1 e₂.2.2 z)) :
    e₁.2.2 = e₂.2.2 ∧ e₁.2.1 = e₂.2.1 := by
  rcases hc with ⟨x, hx₁, hx₂, har₁, har₂⟩ | ⟨z, hz₁, hz₂, har₁, har₂⟩
  · have he₁ := (hs₁.1 x hx₁ har₁).2
    have he₂ := (hs₂.1 x hx₂ har₂).2
    have ha := same_end G hu (active_mem har₁.2.1)
      (active_mem hp₁.1.1) (active_mem hp₂.1.1) he₁ he₂
    have h := hp₁.1
    rw [ha] at h
    exact ⟨G.incoming _ hu _ _ _ h hp₂.1, ha⟩
  · have he₁ := (hs₁.2 z hz₁ har₁).2
    have he₂ := (hs₂.2 z hz₂ har₂).2
    have hb := same_start G (active_mem har₁.1)
      (active_mem hp₁.1.2.1) (active_mem hp₂.1.2.1) he₁ he₂
    have h := hp₁.1
    rw [hb] at h
    exact ⟨hb, G.outgoing _ hu _ _ _ h hp₂.1⟩

end AssignmentHelpers

theorem lemma_roles (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Q A F : Finset (Fin d → ℝ)}
    (hQ : (Q : Set (Fin d → ℝ)) ⊆ frontier K)
    (hA : (A : Set (Fin d → ℝ)) ⊆ frontier K)
    (hDisj : Disjoint Q A)
    (hTF : IsTriangleFree (compatGraph K A))
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (S : Finset ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)))
    (hS : ∀ e ∈ S, isSelectableArrow K Q A F e.1 e.2.1 e.2.2) :
    Nonempty (RolesAssignment K Q A F S) := by
  classical
  obtain ⟨_, _, _, hin, hout, hedge⟩ :=
    lemma_midpoint_digraph hd hK hQ hA hDisj hTF hF
  let G : ShiftFacts K Q A F :=
    ⟨hK, hA, hQ, hDisj, hTF, hF, hin, hout, hedge⟩
  have hterm : ∀ e : Triple d, ∃ s n, e ∈ S →
      Terminal K Q A F e.1 e.2.1 e.2.2 s n := by
    intro e
    by_cases he : e ∈ S
    · obtain ⟨s, n, hr⟩ := terminal_exists G (hS e he)
      exact ⟨s, n, fun _ => hr⟩
    · exact ⟨0, 0, fun h => False.elim (he h)⟩
  choose s n hr using hterm
  have hext : ∀ e : Triple d, ∃ r, e ∈ S →
      ¬ isTwoVertexPath K Q A F (s e) e.2.2 e.2.1 →
      Extension K Q A F e.1 e.2.1 e.2.2 (s e) r := by
    intro e
    by_cases he : e ∈ S
    · by_cases hp : isTwoVertexPath K Q A F (s e) e.2.2 e.2.1
      · exact ⟨(0, false), fun _ hn => False.elim (hn hp)⟩
      · obtain ⟨r, h⟩ := extension_exists G (hS e he) (hr e he) hp
        exact ⟨r, fun _ _ => h⟩
    · exact ⟨(0, false), fun h => False.elim (he h)⟩
  choose r her using hext
  have hsup : ∀ e ∈ S, Suppression K Q A F e.1 e.2.1 e.2.2 (s e) := by
    intro e he
    exact suppression_of_terminal G (hS e he) (hr e he)
  refine ⟨{
    termS := s
    termL := n
    extRole := r
    term_spec := ?_
    charge_inj := ?_
    ext_spec := ?_
    supp_spec := ?_
    ext_inj := ?_
    supp_disj_ext := ?_
    inactive_start_extra := ?_
  }⟩
  · intro e he
    have h := hr e he
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · intro e₁ h₁ e₂ h₂ hp₁ hp₂ hs hb ha
    exact charge_unique G hS hr e₁ h₁ e₂ h₂ hs hb ha
  · intro e he hp
    exact her e he hp
  · intro e he hp
    exact hsup e he
  · intro e₁ h₁ e₂ h₂ ht hp₁ hp₂ he
    exact extensions_unique G (s := s) (r := r) (e₁ := e₁) (e₂ := e₂)
      (hS e₁ h₁) (hS e₂ h₂) (her e₁ h₁ hp₁) (her e₂ h₂ hp₂) ht he
  · intro u hu
    constructor
    · intro e₁ h₁ ht hp₁ e₂ h₂ hs₂ hp₂
      have h₂' := hsup e₂ h₂
      rw [hs₂] at h₂'
      exact extension_suppression_disjoint G (s := s) (r := r)
        (e₁ := e₁) (e₂ := e₂) hu
        (hS e₁ h₁) (her e₁ h₁ hp₁) ht h₂' hp₂
    · intro e₁ h₁ e₂ h₂ hs₁ hs₂ hp₁ hp₂ hc
      have h₁' := hsup e₁ h₁
      have h₂' := hsup e₂ h₂
      rw [hs₁] at h₁'
      rw [hs₂] at h₂'
      obtain ⟨hb, ha⟩ := suppression_targets G (e₁ := e₁) (e₂ := e₂)
        hu h₁' h₂' hp₁ hp₂ hc
      exact charge_unique G hS hr e₁ h₁ e₂ h₂ (hs₁.trans hs₂.symm) hb ha
  · intro u hu y hy p hp hcase
    have hdata : StartData K Q u y p ∧ ∃ v, shiftArrow K Q A F u p v := by
      rcases hcase with ⟨e, he, ht, hn, heq, hpe⟩ |
        ⟨e, he, hs, hpath, har, hne, hpe⟩
      · have h := her e he hn
        rw [ht, heq] at h
        have ha := (hS e he).2.1
        rw [ht] at ha
        rw [hpe]
        exact ⟨extension_start h, e.2.2, ha⟩
      · have h := hsup e he
        rw [hs] at h
        rw [hpe]
        exact ⟨(h.2 y hne har).2, e.2.1, hpath.1⟩
    exact inactive_extra G hu hy hp hdata.1 hdata.2

end HadwigerCommonVertex.MidpointRoles
