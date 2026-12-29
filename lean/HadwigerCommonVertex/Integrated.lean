-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerCommonVertex.FiniteReduction
public import HadwigerCommonVertex.MidpointRoles
public import HadwigerCommonVertex.Patches
public import HadwigerCommonVertex.GallaiEdmonds

/-!
# Section 3 (Part 1): Integrated Odd-Component Bound and Triangle-Free Comparison

Proves Theorem 1.2 (`\label{thm:integrated}`) and Corollary 1.3 (`\label{cor:trifree}`) of
version 1 of the paper:
- `theorem_1_2_proof`: Integrated bound `V_μ(Q ∪ A) - V_μ(Q) ≥ ∫ (|W_A(t)| + o(t) - r(t)) / 2 dμ`,
  plus `r(t) = 0` for `|Q| ≤ 1`, `r(t) ≤ ⌊4|Q|/5⌋`, and `r(t) = 0` when odd girth `≥ 2(|Q| + β) + 1`.
- `corollary_1_3_proof`: `m(C) ≤ V_μ(C)` for triangle-free `G[C]`, strictly under
  `StrictnessHypotheses K C μ`.
-/

open MeasureTheory Set Finset
open scoped Pointwise ENNReal Classical

@[expose] public section

namespace HadwigerCommonVertex.Integrated

open HadwigerCommonVertex.FiniteReduction
open HadwigerCommonVertex.MidpointRoles
open HadwigerCommonVertex.Patches
open HadwigerCommonVertex.GallaiEdmonds

variable {d : ℕ}

private abbrev Pt (n : ℕ) := Fin n → ℝ

/-! ### Helper lemmas for measurability and finite range -/

private lemma isOpen_illuminates_sub {K : Set (Pt d)} (q i : Pt d) :
    IsOpen {t : Pt d | Illuminates K (t - q) i} := by
  have hEq : {t : Pt d | Illuminates K (t - q) i} =
      ({q}ᶜ : Set (Pt d)) ∩ ⋃ (ε : {r : ℝ // 0 < r}), {t : Pt d | i + ε.1 • (t - q) ∈ interior K} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
      Set.mem_iUnion, Illuminates, sub_ne_zero, Subtype.exists, gt_iff_lt, exists_prop]
  rw [hEq]
  refine isOpen_compl_singleton.inter (isOpen_iUnion fun ε => ?_)
  have hcont : Continuous (fun t : Pt d => i + ε.1 • (t - q)) := by fun_prop
  exact isOpen_interior.preimage hcont

private lemma isOpen_add_sub_interior {K : Set (Pt d)} (i q : Pt d) :
    IsOpen {t : Pt d | t + i - q ∈ interior K} := by
  have hcont : Continuous (fun t : Pt d => t + i - q) :=
    (continuous_id.add continuous_const).sub continuous_const
  exact isOpen_interior.preimage hcont

/-- Measurability and finiteness of range for the integrand `ψ` of Theorem 1.2. -/
theorem integrated_integrand_measurable (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (Q A : Finset (Fin d → ℝ)) :
    let ψ : (Fin d → ℝ) → ℝ := fun t =>
      ((activeSet K Q A t).card +
        (oddComponentsCount (unblockedGraph K Q (activeSet K Q A t)) : ℝ) -
        (slotPenalty K Q A t : ℝ)) / 2
    Measurable ψ ∧ (Set.range ψ).Finite := by
  intro ψ
  -- Every `t` induces a finite boolean signature on `A ×ˢ Q` determining `activeSet`, `inactiveSet`,
  -- `SlotEligible`, `ValidSlotAssignment`, `slotPenalty`, and hence `ψ t`.
  let P : Finset (Pt d × Pt d) := A ×ˢ Q
  let sig : Pt d → Finset (Pt d × Pt d) × Finset (Pt d × Pt d) := fun t =>
    (P.filter (fun p => Illuminates K (t - p.2) p.1),
     P.filter (fun p => t + p.1 - p.2 ∈ interior K))
  let Sigs : Finset (Finset (Pt d × Pt d) × Finset (Pt d × Pt d)) := P.powerset ×ˢ P.powerset
  have hsig_mem : ∀ t : Pt d, sig t ∈ Sigs := fun t =>
    Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  have hsig_eq : ∀ t₁ t₂ : Pt d, sig t₁ = sig t₂ → ψ t₁ = ψ t₂ := by
    intro t₁ t₂ hEq
    have h1 : ∀ p ∈ P, Illuminates K (t₁ - p.2) p.1 ↔ Illuminates K (t₂ - p.2) p.1 := by
      intro p hp
      have hfst : (sig t₁).1 = (sig t₂).1 := congrArg Prod.fst hEq
      have hm := Finset.ext_iff.mp hfst p
      simp only [sig, Finset.mem_filter, hp, true_and] at hm
      exact hm
    have h2 : ∀ p ∈ P, t₁ + p.1 - p.2 ∈ interior K ↔ t₂ + p.1 - p.2 ∈ interior K := by
      intro p hp
      have hsnd : (sig t₁).2 = (sig t₂).2 := congrArg Prod.snd hEq
      have hm := Finset.ext_iff.mp hsnd p
      simp only [sig, Finset.mem_filter, hp, true_and] at hm
      exact hm
    have hinact : inactiveSet K Q A t₁ = inactiveSet K Q A t₂ := by
      ext i
      simp only [inactiveSet, Finset.mem_filter]
      constructor
      · rintro ⟨hiA, q, hqQ, hlit⟩
        exact ⟨hiA, q, hqQ, (h1 (i, q) (Finset.mem_product.mpr ⟨hiA, hqQ⟩)).mp hlit⟩
      · rintro ⟨hiA, q, hqQ, hlit⟩
        exact ⟨hiA, q, hqQ, (h1 (i, q) (Finset.mem_product.mpr ⟨hiA, hqQ⟩)).mpr hlit⟩
    have hact : activeSet K Q A t₁ = activeSet K Q A t₂ := by
      simp only [activeSet, hinact]
    have helig : ∀ J slot, SlotEligible K Q A t₁ J slot ↔ SlotEligible K Q A t₂ J slot := by
      intro J slot
      simp only [SlotEligible, hinact]
      refine ⟨fun ⟨hs, hrest⟩ => ⟨hs, ?_⟩, fun ⟨hs, hrest⟩ => ⟨hs, ?_⟩⟩
      · have hsA : slot.1 ∈ A := by simp only [inactiveSet, Finset.mem_filter] at hs; exact hs.1
        cases hdir : slot.2
        · simpa [hdir] using hrest
        · simp only [hdir, ite_true] at hrest ⊢
          rcases hrest with ⟨q, hqQ, htq, w, hwJ, hcompat, hunblk, hwq⟩
          exact ⟨q, hqQ, (h2 (slot.1, q) (Finset.mem_product.mpr ⟨hsA, hqQ⟩)).mp htq,
            w, hwJ, hcompat, hunblk, hwq⟩
      · have hsA : slot.1 ∈ A := by simp only [inactiveSet, Finset.mem_filter] at hs; exact hs.1
        cases hdir : slot.2
        · simpa [hdir] using hrest
        · simp only [hdir, ite_true] at hrest ⊢
          rcases hrest with ⟨q, hqQ, htq, w, hwJ, hcompat, hunblk, hwq⟩
          exact ⟨q, hqQ, (h2 (slot.1, q) (Finset.mem_product.mpr ⟨hsA, hqQ⟩)).mpr htq,
            w, hwJ, hcompat, hunblk, hwq⟩
    have hval : ∀ comps assign,
        ValidSlotAssignment K Q A t₁ comps assign ↔ ValidSlotAssignment K Q A t₂ comps assign := by
      intro comps assign
      unfold ValidSlotAssignment
      rw [hact]
      simp only [helig]
    have hsp : slotPenalty K Q A t₁ = slotPenalty K Q A t₂ := by
      unfold slotPenalty
      congr 1; ext k; simp only [Set.mem_setOf_eq, hval]
    dsimp only [ψ]
    rw [hact, hsp]
  have hfiber_meas : ∀ σ ∈ Sigs, MeasurableSet {t : Pt d | sig t = σ} := by
    intro σ _hσ
    have hEq : {t : Pt d | sig t = σ} =
        (⋂ p ∈ P, if p ∈ σ.1 then {t : Pt d | Illuminates K (t - p.2) p.1}
          else {t : Pt d | ¬ Illuminates K (t - p.2) p.1}) ∩
        (⋂ p ∈ P, if p ∈ σ.2 then {t : Pt d | t + p.1 - p.2 ∈ interior K}
          else {t : Pt d | t + p.1 - p.2 ∉ interior K}) := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Prod.ext_iff, sig, Finset.ext_iff,
        Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun p hp => ?_, fun p hp => ?_⟩
        · by_cases hm : p ∈ σ.1
          · simp only [hm, ite_true, Set.mem_setOf_eq]; exact ((h1 p).mpr hm).2
          · simp only [hm, ite_false, Set.mem_setOf_eq]; exact fun hl => hm ((h1 p).mp ⟨hp, hl⟩)
        · by_cases hm : p ∈ σ.2
          · simp only [hm, ite_true, Set.mem_setOf_eq]; exact ((h2 p).mpr hm).2
          · simp only [hm, ite_false, Set.mem_setOf_eq]; exact fun hl => hm ((h2 p).mp ⟨hp, hl⟩)
      · rintro ⟨h1, h2⟩
        refine ⟨fun p => ?_, fun p => ?_⟩
        · constructor
          · rintro ⟨hp, hl⟩
            by_contra hm
            have := h1 p hp
            simp only [hm, ite_false, Set.mem_setOf_eq] at this
            exact this hl
          · intro hm
            have hp : p ∈ P := (Finset.mem_powerset.mp (Finset.mem_product.mp _hσ).1) hm
            have := h1 p hp
            simp only [hm, ite_true, Set.mem_setOf_eq] at this
            exact ⟨hp, this⟩
        · constructor
          · rintro ⟨hp, hl⟩
            by_contra hm
            have := h2 p hp
            simp only [hm, ite_false, Set.mem_setOf_eq] at this
            exact this hl
          · intro hm
            have hp : p ∈ P := (Finset.mem_powerset.mp (Finset.mem_product.mp _hσ).2) hm
            have := h2 p hp
            simp only [hm, ite_true, Set.mem_setOf_eq] at this
            exact ⟨hp, this⟩
    rw [hEq]
    refine (Finset.measurableSet_biInter P fun p _ => ?_).inter
      (Finset.measurableSet_biInter P fun p _ => ?_)
    · split_ifs
      · exact (isOpen_illuminates_sub p.2 p.1).measurableSet
      · exact (isOpen_illuminates_sub p.2 p.1).measurableSet.compl
    · split_ifs
      · exact (isOpen_add_sub_interior p.1 p.2).measurableSet
      · exact (isOpen_add_sub_interior p.1 p.2).measurableSet.compl
  refine ⟨?_, ?_⟩
  · intro s _hs
    have hpre : ψ ⁻¹' s =
        ⋃ σ ∈ Sigs.filter (fun σ => ∃ t : Pt d, sig t = σ ∧ ψ t ∈ s), {t : Pt d | sig t = σ} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Set.mem_setOf_eq, exists_prop]
      constructor
      · intro ht
        exact ⟨sig t, ⟨hsig_mem t, t, rfl, ht⟩, rfl⟩
      · rintro ⟨σ, ⟨_, t', ht', hψt'⟩, hts⟩
        rw [hsig_eq t t' (hts.trans ht'.symm)]
        exact hψt'
    rw [hpre]
    exact Finset.measurableSet_biUnion _ fun σ hσ => hfiber_meas σ (Finset.mem_filter.mp hσ).1
  · let valOf : Finset (Pt d × Pt d) × Finset (Pt d × Pt d) → ℝ := fun σ =>
      if h : ∃ t : Pt d, sig t = σ then ψ (Classical.choose h) else 0
    refine (Sigs.image valOf).finite_toSet.subset ?_
    rintro y ⟨t, rfl⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨sig t, hsig_mem t, ?_⟩)
    have hex : ∃ t' : Pt d, sig t' = sig t := ⟨t, rfl⟩
    simp only [valOf, dif_pos hex]
    exact hsig_eq (Classical.choose hex) t (Classical.choose_spec hex)

/-! ### Section 2: Slot penalty bounds (Theorem 1.2 parts 1 & 2) -/

private lemma card_filter_illuminates_le_two {K : Set (Pt d)} {C A : Finset (Pt d)}
    (hTF : IsTriangleFree (compatGraph K C)) (hAC : A ⊆ C) (v : Pt d) :
    (A.filter (fun i => Illuminates K v i)).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  have h3 : 3 ≤ (A.filter (fun i => Illuminates K v i)).card := hgt
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq h3
  rw [Finset.card_eq_three] at hScard
  rcases hScard with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have hx := Finset.mem_filter.mp (hSsub (Finset.mem_insert_self x _))
  have hy := Finset.mem_filter.mp (hSsub (Finset.mem_insert_of_mem (Finset.mem_insert_self y _)))
  have hz := Finset.mem_filter.mp (hSsub (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))))
  exact hTF ⟨x, hAC hx.1⟩ ⟨y, hAC hy.1⟩ ⟨z, hAC hz.1⟩
    ⟨hxy, v, hx.2, hy.2⟩ ⟨hyz, v, hy.2, hz.2⟩ ⟨hxz, v, hx.2, hz.2⟩

private lemma card_inactiveSet_le_two_mul {K : Set (Pt d)} {C A Q : Finset (Pt d)}
    (hTF : IsTriangleFree (compatGraph K C)) (hAC : A ⊆ C) (t : Pt d) :
    (inactiveSet K Q A t).card ≤ 2 * Q.card := by
  have hsub : inactiveSet K Q A t ⊆ Q.biUnion (fun q => A.filter (fun i => Illuminates K (t - q) i)) := by
    intro i hi
    simp only [inactiveSet, Finset.mem_filter] at hi
    rcases hi with ⟨hiA, q, hqQ, hlit⟩
    exact Finset.mem_biUnion.mpr ⟨q, hqQ, Finset.mem_filter.mpr ⟨hiA, hlit⟩⟩
  calc
    (inactiveSet K Q A t).card ≤
        (Q.biUnion (fun q => A.filter (fun i => Illuminates K (t - q) i))).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ q ∈ Q, (A.filter (fun i => Illuminates K (t - q) i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, 2 := Finset.sum_le_sum fun q _ => card_filter_illuminates_le_two hTF hAC (t - q)
    _ = 2 * Q.card := by simp [mul_comm]

private lemma oddGirth_attained_of_lt_top {V : Type*} (F : SimpleGraph V)
    (hlt : oddGirth F < ⊤) :
    ∃ (k : ℕ) (f : Fin k → V), IsOddCycleMap F k f ∧ (k : ℕ∞) = oddGirth F := by
  let S : Set ℕ∞ := {n : ℕ∞ | ∃ (k : ℕ) (f : Fin k → V), n = (k : ℕ∞) ∧ IsOddCycleMap F k f}
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have htop : oddGirth F = ⊤ := by unfold oddGirth; change sInf S = ⊤; rw [hemp, sInf_empty]
    exact hlt.ne htop
  have hmem : sInf S ∈ S := csInf_mem hne
  rcases hmem with ⟨k, f, hk, hcyc⟩
  exact ⟨k, f, hcyc, hk.symm⟩

private lemma oddCycle_len_ge_five_of_tf {K : Set (Pt d)} {C Q J : Finset (Pt d)}
    (hTF : IsTriangleFree (compatGraph K C)) (hJC : J ⊆ C)
    {k : ℕ} {f : Fin k → J} (hcyc : IsOddCycleMap (unblockedGraph K Q J) k f) :
    5 ≤ k := by
  rcases hcyc with ⟨⟨m, hm⟩, hk3, hinj, hadj⟩
  have hne3 : k ≠ 3 := by
    intro hk3'
    subst hk3'
    have h01 : AreCompatible K (f ⟨0, by omega⟩).1 (f ⟨1, by omega⟩).1 := by
      simpa [finSucc] using (hadj ⟨0, by omega⟩).1
    have h12 : AreCompatible K (f ⟨1, by omega⟩).1 (f ⟨2, by omega⟩).1 := by
      simpa [finSucc] using (hadj ⟨1, by omega⟩).1
    have h20 : AreCompatible K (f ⟨2, by omega⟩).1 (f ⟨0, by omega⟩).1 := by
      simpa [finSucc] using (hadj ⟨2, by omega⟩).1
    have h02 : AreCompatible K (f ⟨0, by omega⟩).1 (f ⟨2, by omega⟩).1 := by
      rcases h20 with ⟨hne, u, hu2, hu0⟩
      exact ⟨hne.symm, u, hu0, hu2⟩
    exact hTF ⟨(f ⟨0, by omega⟩).1, hJC (f ⟨0, by omega⟩).2⟩
      ⟨(f ⟨1, by omega⟩).1, hJC (f ⟨1, by omega⟩).2⟩
      ⟨(f ⟨2, by omega⟩).1, hJC (f ⟨2, by omega⟩).2⟩ h01 h12 h02
  omega

set_option maxHeartbeats 800000 in
/-- Slot penalty upper bounds (parts (1) and (2) of Theorem 1.2). -/
theorem slotPenalty_bounds (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Q C A : Finset (Fin d → ℝ)}
    (hQ : (Q : Set (Fin d → ℝ)) ⊆ frontier K)
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hDisj : Disjoint Q C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hAC : A ⊆ C) :
    (Q.card ≤ 1 → ∀ t ∈ interior K, slotPenalty K Q A t = 0) ∧
    (∀ t ∈ interior K, slotPenalty K Q A t ≤ (4 * Q.card) / 5) ∧
    ((∀ (k : ℕ) (f : Fin k → A), IsOddCycleMap (unblockedGraph K Q A) k f →
        2 * (Q.card + betaCount K Q A) + 1 ≤ k) →
      ∀ t ∈ interior K, slotPenalty K Q A t = 0) := by
  have hbound : ∀ t ∈ interior K, slotPenalty K Q A t ≤ (4 * Q.card) / 5 := by
    intro t _ht
    unfold slotPenalty
    refine csSup_le ?_ ?_
    · refine ⟨0, ∅, fun _ => ∅, ⟨fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim⟩, rfl⟩
    · rintro m ⟨comps, assign, ⟨hvalid, hdisj⟩, rfl⟩
      have h5 : ∀ J ∈ comps, 5 ≤ (assign J).card := by
        intro J hJ
        rcases hvalid J hJ with ⟨hJcomp, _, hgirth_lt, hcard_eq, _⟩
        rcases hJcomp with ⟨c, hc⟩
        have hJA : J ⊆ A := fun x hx => by
          have hxW := ((hc x).mp hx).1
          simp only [activeSet, Finset.mem_sdiff] at hxW
          exact hxW.1
        obtain ⟨k, f, hcyc, hk_eq⟩ := oddGirth_attained_of_lt_top (unblockedGraph K Q J) hgirth_lt
        have hk5 := oddCycle_len_ge_five_of_tf hTF (hJA.trans hAC) hcyc
        have hcard_k : (assign J).card = k := by
          have : ((assign J).card : ℕ∞) = (k : ℕ∞) := hcard_eq.trans hk_eq.symm
          exact Nat.cast_injective this
        omega
      have hsub : comps.biUnion assign ⊆ inactiveSet K Q A t ×ˢ ({false, true} : Finset Bool) := by
        intro s hs
        rcases Finset.mem_biUnion.mp hs with ⟨J, hJ, hsJ⟩
        have helig := (hvalid J hJ).2.2.2.2 s hsJ
        refine Finset.mem_product.mpr ⟨helig.1, ?_⟩
        cases s.2 <;> simp
      have hsum_le : 5 * comps.card ≤ 4 * Q.card := by
        have h1 : 5 * comps.card ≤ ∑ J ∈ comps, (assign J).card := by
          calc
            5 * comps.card = ∑ _J ∈ comps, 5 := by simp [mul_comm]
            _ ≤ ∑ J ∈ comps, (assign J).card := Finset.sum_le_sum h5
        have h2 : ∑ J ∈ comps, (assign J).card = (comps.biUnion assign).card :=
          (Finset.card_biUnion (fun J₁ h1 J₂ h2 hne => hdisj J₁ h1 J₂ h2 hne)).symm
        have h3 : (comps.biUnion assign).card ≤ (inactiveSet K Q A t ×ˢ ({false, true} : Finset Bool)).card :=
          Finset.card_le_card hsub
        have h4 : (inactiveSet K Q A t ×ˢ ({false, true} : Finset Bool)).card =
            2 * (inactiveSet K Q A t).card := by
          rw [Finset.card_product, Finset.card_pair (by decide), mul_comm]
        have h5' := card_inactiveSet_le_two_mul (Q := Q) hTF hAC t
        omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  refine ⟨fun hQ1 t ht => ?_, hbound, fun hgirth t ht => ?_⟩
  · have hle := hbound t ht
    have h0 : (4 * Q.card) / 5 = 0 := by omega
    omega
  · -- Girth threshold part (2)
    unfold slotPenalty
    apply le_antisymm _ (Nat.zero_le _)
    refine csSup_le ?_ ?_
    · refine ⟨0, ∅, fun _ => ∅, ⟨fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim⟩, rfl⟩
    · rintro m ⟨comps, assign, ⟨hvalid, hdisj⟩, rfl⟩
      by_contra hpos
      have hne : comps.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨J₀, hJ₀⟩ := hne
      -- Total used slots `U = comps.biUnion assign` has size ≥ `2 * (Q.card + betaCount) + 1`:
      let U : Finset (Pt d × Bool) := comps.biUnion assign
      have hU_ge : 2 * (Q.card + betaCount K Q A) + 1 ≤ U.card := by
        rcases hvalid J₀ hJ₀ with ⟨⟨c, hc⟩, _, hgirth_lt, hcard_eq, _⟩
        have hJ₀A : J₀ ⊆ A := fun x hx => by
          have hxW := ((hc x).mp hx).1
          simp only [activeSet, Finset.mem_sdiff] at hxW
          exact hxW.1
        obtain ⟨k, f, hcyc, hk_eq⟩ := oddGirth_attained_of_lt_top (unblockedGraph K Q J₀) hgirth_lt
        let fA : Fin k → A := fun r => ⟨(f r).1, hJ₀A (f r).2⟩
        have hcycA : IsOddCycleMap (unblockedGraph K Q A) k fA :=
          ⟨hcyc.1, hcyc.2.1, fun r₁ r₂ h => hcyc.2.2.1 (Subtype.ext (congrArg (Subtype.val : A → Pt d) h)),
           fun r => hcyc.2.2.2 r⟩
        have hk_ge := hgirth k fA hcycA
        have hcard_k : (assign J₀).card = k :=
          Nat.cast_injective (hcard_eq.trans hk_eq.symm)
        have hleU : (assign J₀).card ≤ U.card :=
          Finset.card_le_card (Finset.subset_biUnion_of_mem assign hJ₀)
        omega
      -- Assign each `y ∈ inactiveSet K Q A t` to an owner `q ∈ Q`:
      have howner_ex : ∀ y : Pt d, y ∈ inactiveSet K Q A t →
          ∃ q ∈ Q, Illuminates K (t - q) y ∧
            ((y, true) ∈ U →
              ∃ w ∈ activeSet K Q A t,
                AreCompatible K y w ∧ (∀ q' ∈ Q, y + w - q' ∉ K) ∧ AreCompatible K w q) := by
        intro y hy
        by_cases hst : (y, true) ∈ U
        · rcases Finset.mem_biUnion.mp hst with ⟨J, hJ, hmemJ⟩
          have helig := (hvalid J hJ).2.2.2.2 (y, true) hmemJ
          simp only [SlotEligible, ite_true] at helig
          rcases helig.2 with ⟨q, hqQ, htq, w, hwJ, hyw, hunblk, hwq⟩
          have hlit : Illuminates K (t - q) y := by
            refine ⟨sub_ne_zero.mpr (fun h => (hQ hqQ).2 (h ▸ ht)), 1, one_pos, ?_⟩
            rw [one_smul, show y + (t - q) = t + y - q by abel]
            exact htq
          rcases (hvalid J hJ).1 with ⟨c, hc⟩
          have hwW : w ∈ activeSet K Q A t := ((hc w).mp hwJ).1
          exact ⟨q, hqQ, hlit, fun _ => ⟨w, hwW, hyw, hunblk, hwq⟩⟩
        · simp only [inactiveSet, Finset.mem_filter] at hy
          rcases hy.2 with ⟨q, hqQ, hlit⟩
          exact ⟨q, hqQ, hlit, fun h => (hst h).elim⟩
      let owner : Pt d → Pt d := fun y =>
        if hy : y ∈ inactiveSet K Q A t then Classical.choose (howner_ex y hy) else 0
      have howner_spec : ∀ y (hy : y ∈ inactiveSet K Q A t),
          owner y ∈ Q ∧ Illuminates K (t - owner y) y ∧
          ((y, true) ∈ U →
            ∃ w ∈ activeSet K Q A t,
              AreCompatible K y w ∧ (∀ q' ∈ Q, y + w - q' ∉ K) ∧ AreCompatible K w (owner y)) := by
        intro y hy
        simpa [owner, hy] using Classical.choose_spec (howner_ex y hy)
      -- Partition `U` by `owner s.1 ∈ Q`:
      have hU_sub : U ⊆ Q.biUnion (fun q => U.filter (fun s => owner s.1 = q)) := by
        intro s hs
        rcases Finset.mem_biUnion.mp hs with ⟨J, hJ, hsJ⟩
        have hy := ((hvalid J hJ).2.2.2.2 s hsJ).1
        exact Finset.mem_biUnion.mpr ⟨owner s.1, (howner_spec s.1 hy).1,
          Finset.mem_filter.mpr ⟨hs, rfl⟩⟩
      let betaSet : Finset (Pt d) := Q.filter (fun q =>
        ∃ y ∈ A, ∃ z ∈ A, IsSupportedPair K q y z ∧
          ∃ w ∈ A, w ≠ y ∧ w ≠ z ∧ AreCompatible K w q ∧
            ((AreCompatible K y w ∧ ∀ q' ∈ Q, y + w - q' ∉ K) ∨
             (AreCompatible K z w ∧ ∀ q' ∈ Q, z + w - q' ∉ K)))
      have hUq_le : ∀ q ∈ Q,
          (U.filter (fun s => owner s.1 = q)).card ≤ 2 + if q ∈ betaSet then 2 else 0 := by
        intro q hqQ
        let Fq := (inactiveSet K Q A t).filter (fun y => owner y = q)
        have hFq_sub : Fq ⊆ A.filter (fun y => Illuminates K (t - q) y) := by
          intro y hy
          have hy1 := (Finset.mem_filter.mp hy).1
          have hy2 := (Finset.mem_filter.mp hy).2
          have hyA : y ∈ A := by simp only [inactiveSet, Finset.mem_filter] at hy1; exact hy1.1
          have hlit := (howner_spec y hy1).2.1
          rw [hy2] at hlit
          exact Finset.mem_filter.mpr ⟨hyA, hlit⟩
        have hFq_le2 : Fq.card ≤ 2 :=
          (Finset.card_le_card hFq_sub).trans (card_filter_illuminates_le_two hTF hAC (t - q))
        have hUq_sub_prod : U.filter (fun s => owner s.1 = q) ⊆ Fq ×ˢ ({false, true} : Finset Bool) := by
          intro s hs
          have hsU := (Finset.mem_filter.mp hs).1
          have hso := (Finset.mem_filter.mp hs).2
          rcases Finset.mem_biUnion.mp hsU with ⟨J, hJ, hsJ⟩
          have hy := ((hvalid J hJ).2.2.2.2 s hsJ).1
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hy, hso⟩, ?_⟩
          cases s.2 <;> simp
        have hUq_le4 : (U.filter (fun s => owner s.1 = q)).card ≤ 2 * Fq.card := by
          calc
            (U.filter (fun s => owner s.1 = q)).card ≤ (Fq ×ˢ ({false, true} : Finset Bool)).card :=
              Finset.card_le_card hUq_sub_prod
            _ = 2 * Fq.card := by rw [Finset.card_product, Finset.card_pair (by decide), mul_comm]
        by_cases hgt2 : 2 < (U.filter (fun s => owner s.1 = q)).card
        · -- Then `Fq.card = 2`, say `{y, z}`, and at least one of `(y, true), (z, true)` is in `U`!
          have hFq2 : Fq.card = 2 := by omega
          rw [Finset.card_eq_two] at hFq2
          rcases hFq2 with ⟨y, z, hyz, hFq_eq⟩
          have hyFq : y ∈ Fq := hFq_eq ▸ by simp
          have hzFq : z ∈ Fq := hFq_eq ▸ by simp
          have hyI := (Finset.mem_filter.mp hyFq).1
          have hzI := (Finset.mem_filter.mp hzFq).1
          have hyo := (Finset.mem_filter.mp hyFq).2
          have hzo := (Finset.mem_filter.mp hzFq).2
          have hyA : y ∈ A := by simp only [inactiveSet, Finset.mem_filter] at hyI; exact hyI.1
          have hzA : z ∈ A := by simp only [inactiveSet, Finset.mem_filter] at hzI; exact hzI.1
          have hlit_y : Illuminates K (t - q) y := hyo ▸ (howner_spec y hyI).2.1
          have hlit_z : Illuminates K (t - q) z := hzo ▸ (howner_spec z hzI).2.1
          have hlit_q : Illuminates K (t - q) q := by
            refine ⟨sub_ne_zero.mpr (fun h => (hQ hqQ).2 (h ▸ ht)), 1, one_pos, ?_⟩
            rw [one_smul, show q + (t - q) = t by abel]
            exact ht
          have hsupp : IsSupportedPair K q y z := ⟨hyz, t - q, hlit_y, hlit_z, hlit_q⟩
          have htrue_ex : (y, true) ∈ U ∨ (z, true) ∈ U := by
            by_contra hno
            push Not at hno
            have hsub2 : U.filter (fun s => owner s.1 = q) ⊆ {(y, false), (z, false)} := by
              intro s hs
              have hsP := hUq_sub_prod hs
              have hs1 : s.1 ∈ Fq := (Finset.mem_product.mp hsP).1
              rw [hFq_eq] at hs1
              rcases Finset.mem_insert.mp hs1 with hsy | hsz
              · cases hb : s.2
                · simp [Prod.ext_iff, hsy, hb]
                · exfalso
                  have hseq : s = (y, true) := Prod.ext hsy hb
                  exact hno.1 (hseq ▸ (Finset.mem_filter.mp hs).1)
              · have hsz' : s.1 = z := Finset.mem_singleton.mp hsz
                cases hb : s.2
                · simp [Prod.ext_iff, hsz', hb]
                · exfalso
                  have hseq : s = (z, true) := Prod.ext hsz' hb
                  exact hno.2 (hseq ▸ (Finset.mem_filter.mp hs).1)
            have hle2 : (U.filter (fun s => owner s.1 = q)).card ≤ 2 :=
              (Finset.card_le_card hsub2).trans (Finset.card_le_two)
            omega
          have hq_beta : q ∈ betaSet := by
            refine Finset.mem_filter.mpr ⟨hqQ, y, hyA, z, hzA, hsupp, ?_⟩
            rcases htrue_ex with hyt | hzt
            · obtain ⟨w, hwW, hyw, hunblk, hwq⟩ := (howner_spec y hyI).2.2 hyt
              rw [hyo] at hwq
              have hwA : w ∈ A := by simp only [activeSet, Finset.mem_sdiff] at hwW; exact hwW.1
              have hwy : w ≠ y := fun h => by
                simp only [activeSet, Finset.mem_sdiff] at hwW; exact hwW.2 (h ▸ hyI)
              have hwz : w ≠ z := fun h => by
                simp only [activeSet, Finset.mem_sdiff] at hwW; exact hwW.2 (h ▸ hzI)
              exact ⟨w, hwA, hwy, hwz, hwq, Or.inl ⟨hyw, hunblk⟩⟩
            · obtain ⟨w, hwW, hzw, hunblk, hwq⟩ := (howner_spec z hzI).2.2 hzt
              rw [hzo] at hwq
              have hwA : w ∈ A := by simp only [activeSet, Finset.mem_sdiff] at hwW; exact hwW.1
              have hwy : w ≠ y := fun h => by
                simp only [activeSet, Finset.mem_sdiff] at hwW; exact hwW.2 (h ▸ hyI)
              have hwz : w ≠ z := fun h => by
                simp only [activeSet, Finset.mem_sdiff] at hwW; exact hwW.2 (h ▸ hzI)
              exact ⟨w, hwA, hwy, hwz, hwq, Or.inr ⟨hzw, hunblk⟩⟩
          simp only [hq_beta, ite_true]
          omega
        · omega
      have hU_le : U.card ≤ 2 * (Q.card + betaCount K Q A) := by
        have h1 : U.card ≤ ∑ q ∈ Q, (U.filter (fun s => owner s.1 = q)).card :=
          (Finset.card_le_card hU_sub).trans Finset.card_biUnion_le
        have h2 : ∑ q ∈ Q, (U.filter (fun s => owner s.1 = q)).card ≤
            ∑ q ∈ Q, (2 + if q ∈ betaSet then 2 else 0) :=
          Finset.sum_le_sum hUq_le
        have h3 : ∑ q ∈ Q, (2 + if q ∈ betaSet then 2 else 0) =
            2 * Q.card + 2 * betaSet.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
            Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
          have hflt : Q.filter (fun q => q ∈ betaSet) = betaSet := by
            ext q
            simp only [Finset.mem_filter, betaSet]
            exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
          rw [hflt]
          ring
        have hbeta : betaSet.card = betaCount K Q A := by
          unfold betaCount
          refine Finset.card_bij (fun q _ => q) ?_ (fun _ _ _ _ h => h) ?_
          · intro q hq; simp only [betaSet, Finset.mem_filter] at hq ⊢; exact hq
          · intro q hq; exact ⟨q, by simp only [betaSet, Finset.mem_filter] at hq ⊢; exact hq, rfl⟩
        omega
      omega

/-! ### Section 3: Finite-sample integrated bound (`finite_integrated_bound`) -/

private def onOddCycleAt (K : Set (Pt d)) (Q A F : Finset (Pt d)) (t a b : Pt d) : Prop :=
  ∃ (k : ℕ) (f : Fin k → Pt d),
    Odd k ∧ 3 ≤ k ∧ Function.Injective f ∧
    (∀ r : Fin k, shiftArrow K Q A F t (f r) (f (finSucc r))) ∧
    ∃ r : Fin k, f r = a ∧ f (finSucc r) = b

private lemma oddCycle_arrow_selectable {K : Set (Pt d)} {Q A F : Finset (Pt d)}
    {t a b : Pt d} (ht : t ∈ F) (hcyc : onOddCycleAt K Q A F t a b) :
    isSelectableArrow K Q A F t a b := by
  rcases hcyc with ⟨k, f, _, hk3, hinj, hadj, r, rfl, rfl⟩
  have hr : r.val < k := r.isLt
  have hne1 : finPred r ≠ finSucc r := by
    intro h
    have hval := congrArg Fin.val h
    simp only [finPred, finSucc] at hval
    have h1 : (r.val + k - 1) % k = if r.val = 0 then k - 1 else r.val - 1 := by
      split_ifs with h0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
      · rw [show r.val + k - 1 = (r.val - 1) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    have h2 : (r.val + 1) % k = if r.val + 1 = k then 0 else r.val + 1 := by
      split_ifs with hlast
      · rw [hlast, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [h1, h2] at hval
    split_ifs at hval <;> omega
  have hne2 : finSucc (finSucc r) ≠ r := by
    intro h
    have hval := congrArg Fin.val h
    simp only [finSucc] at hval
    have h1 : ((r.val + 1) % k + 1) % k = (r.val + 2) % k := by
      rw [Nat.mod_add_mod]
    rw [h1] at hval
    have h2 : (r.val + 2) % k = if r.val + 2 < k then r.val + 2 else r.val + 2 - k := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · conv_lhs => rw [show r.val + 2 = (r.val + 2 - k) + k by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h2] at hval
    split_ifs at hval <;> omega
  have hpred : finSucc (finPred r) = r := by
    ext
    simp only [finSucc, finPred]
    rw [Nat.mod_add_mod, show r.val + k - 1 + 1 = r.val + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hr]
  refine ⟨ht, hadj r,
    ⟨f (finPred r), fun h => hne1 (hinj h), by have := hadj (finPred r); rwa [hpred] at this⟩,
    ⟨f (finSucc (finSucc r)), fun h => hne2 (hinj h), hadj (finSucc r)⟩⟩

private lemma exists_oddCycle_in_odd_component {K : Set (Pt d)} {Q A F : Finset (Pt d)}
    {t : Pt d} {J : Finset (Pt d)}
    (hJodd : Odd J.card)
    (hJ_closed : ∀ u ∈ J, ∀ v : Pt d,
      (shiftArrow K Q A F t u v → v ∈ J) ∧ (shiftArrow K Q A F t v u → v ∈ J))
    (hin : ∀ i j₁ j₂ : Pt d, shiftArrow K Q A F t j₁ i → shiftArrow K Q A F t j₂ i → j₁ = j₂)
    (hout : ∀ j i₁ i₂ : Pt d, shiftArrow K Q A F t j i₁ → shiftArrow K Q A F t j i₂ → i₁ = i₂)
    (hstarts : ∀ u ∈ J, (∀ v, ¬ shiftArrow K Q A F t v u) →
      ∃ w ∈ J, isTwoVertexPath K Q A F t u w) :
    ∃ (k : ℕ) (f : Fin k → Pt d),
      Odd k ∧ 3 ≤ k ∧ Function.Injective f ∧ (∀ r, f r ∈ J) ∧
      (∀ r : Fin k, shiftArrow K Q A F t (f r) (f (finSucc r))) := by
  let PathVerts : Finset (Pt d) :=
    J.filter (fun u => (∃ w, isTwoVertexPath K Q A F t u w) ∨ (∃ w, isTwoVertexPath K Q A F t w u))
  -- `PathVerts` has even cardinality because it partitions into pairs `{u, w}` of 2-vertex paths:
  have hPV_even : Even PathVerts.card := by
    let Starts := J.filter (fun u => ∃ w, isTwoVertexPath K Q A F t u w)
    let Ends := J.filter (fun u => ∃ w, isTwoVertexPath K Q A F t w u)
    have hdisj : Disjoint Starts Ends := by
      rw [Finset.disjoint_left]
      intro u huS huE
      rcases (Finset.mem_filter.mp huS).2 with ⟨w₁, h1⟩
      rcases (Finset.mem_filter.mp huE).2 with ⟨w₂, h2⟩
      exact h1.2.1 w₂ h2.1
    have hunion : Starts ∪ Ends = PathVerts := by
      ext u; simp only [Starts, Ends, PathVerts, Finset.mem_union, Finset.mem_filter]; tauto
    have hbij : Starts.card = Ends.card := by
      refine Finset.card_bij (fun u hu => Classical.choose (Finset.mem_filter.mp hu).2) ?_ ?_ ?_
      · intro u hu
        have h2v := Classical.choose_spec (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr ⟨(hJ_closed u (Finset.mem_filter.mp hu).1 _).1 h2v.1, u, h2v⟩
      · intro u₁ hu₁ u₂ hu₂ hEq
        have h1 := Classical.choose_spec (Finset.mem_filter.mp hu₁).2
        have h2 := Classical.choose_spec (Finset.mem_filter.mp hu₂).2
        rw [← hEq] at h2
        exact hin _ u₁ u₂ h1.1 h2.1
      · intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨u, h2v⟩
        have huJ : u ∈ J := (hJ_closed w (Finset.mem_filter.mp hw).1 u).2 h2v.1
        have huS : u ∈ Starts := Finset.mem_filter.mpr ⟨huJ, w, h2v⟩
        refine ⟨u, huS, ?_⟩
        have h2v' := Classical.choose_spec (Finset.mem_filter.mp huS).2
        exact hout u _ w h2v'.1 h2v.1
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hbij]
    exact ⟨Ends.card, by ring⟩
  let Cyc : Finset (Pt d) := J \ PathVerts
  have hCyc_odd : Odd Cyc.card := by
    have hsub : PathVerts ⊆ J := Finset.filter_subset _ _
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    rcases hJodd with ⟨a, ha⟩
    rcases hPV_even with ⟨b, hb⟩
    dsimp only [Cyc]
    exact ⟨a - b, by omega⟩
  -- Every vertex in `Cyc` has a unique predecessor in `Cyc` and a unique successor in `Cyc`:
  have hCyc_pred : ∀ v ∈ Cyc, ∃ u ∈ Cyc, shiftArrow K Q A F t u v := by
    intro v hv
    have hvJ : v ∈ J := (Finset.mem_sdiff.mp hv).1
    have hvNP : v ∉ PathVerts := (Finset.mem_sdiff.mp hv).2
    have hex : ∃ u, shiftArrow K Q A F t u v := by
      by_contra hno
      push Not at hno
      obtain ⟨w, _, h2v⟩ := hstarts v hvJ hno
      exact hvNP (Finset.mem_filter.mpr ⟨hvJ, Or.inl ⟨w, h2v⟩⟩)
    rcases hex with ⟨u, huv⟩
    have huJ : u ∈ J := (hJ_closed v hvJ u).2 huv
    have huNP : u ∉ PathVerts := by
      intro huP
      rcases (Finset.mem_filter.mp huP).2 with ⟨w, h2v⟩ | ⟨w, h2v⟩
      · have hwv : w = v := hout u w v h2v.1 huv
        exact hvNP (Finset.mem_filter.mpr ⟨hvJ, Or.inr ⟨u, hwv ▸ h2v⟩⟩)
      · exact h2v.2.2 v huv
    exact ⟨u, Finset.mem_sdiff.mpr ⟨huJ, huNP⟩, huv⟩
  -- Since `u ↦ unique predecessor` is an injective map `Cyc → Cyc`, it is a bijection (hence every
  -- vertex of `Cyc` also has a unique successor in `Cyc`)!
  let predFn : Cyc → Cyc := fun v =>
    ⟨Classical.choose (hCyc_pred v.1 v.2), (Classical.choose_spec (hCyc_pred v.1 v.2)).1⟩
  have hpred_arr : ∀ v : Cyc, shiftArrow K Q A F t (predFn v).1 v.1 := fun v =>
    (Classical.choose_spec (hCyc_pred v.1 v.2)).2
  have hpred_inj : Function.Injective predFn := by
    intro v₁ v₂ hEq
    have h1 := hpred_arr v₁
    have h2 := hpred_arr v₂
    rw [hEq] at h1
    exact Subtype.ext (hout _ v₁.1 v₂.1 h1 h2)
  have hpred_bij : Function.Bijective predFn := Finite.injective_iff_bijective.mp hpred_inj
  -- Let `σ` be the forward permutation `predFn⁻¹ : Equiv.Perm Cyc`:
  let σ : Equiv.Perm Cyc := (Equiv.ofBijective predFn hpred_bij).symm
  have hσ_arr : ∀ v : Cyc, shiftArrow K Q A F t v.1 (σ v).1 := by
    intro v
    have h1 := hpred_arr (σ v)
    have h2 : predFn (σ v) = v := (Equiv.ofBijective predFn hpred_bij).apply_symm_apply v
    rw [h2] at h1
    exact h1
  -- Since `Odd (Fintype.card Cyc)`, some `v₀ : Cyc` has an orbit of odd size under `σ`!
  -- Consider the equivalence relation `v ~ w ↔ ∃ n : ℤ, (σ ^ n) v = w`:
  have hex_odd_orb : ∃ v₀ : Cyc, Odd (Finset.univ.filter (fun w : Cyc => ∃ n : ℕ, (σ^[n]) v₀ = w)).card := by
    by_contra hall
    push Not at hall
    -- Partition `Finset.univ : Finset Cyc` into orbits; each orbit has even size, contradicting `Odd Cyc.card`:
    let orb : Cyc → Finset Cyc := fun v => Finset.univ.filter (fun w : Cyc => ∃ n : ℕ, (σ^[n]) v = w)
    have horb_mem : ∀ v : Cyc, v ∈ orb v := fun v =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
    have horb_eq : ∀ u v : Cyc, v ∈ orb u → orb v = orb u := by
      intro u v hvu
      rcases (Finset.mem_filter.mp hvu).2 with ⟨m, hm⟩
      ext w
      simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨n + m, by rw [Function.iterate_add_apply, hm]⟩
      · rintro ⟨n, rfl⟩
        -- Since `σ` is a finite permutation, `σ ^ (orderOf σ) = 1`, so `σ` has a positive power returning to `u`!
        let k := orderOf σ
        have hk_pos : 0 < k := orderOf_pos σ
        have hpow_iter : ∀ (m : ℕ) (x : Cyc), (σ^[m]) x = (σ ^ m) x := by
          intro m; induction m with
          | zero => intro x; rfl
          | succ m ih => intro x; rw [Function.iterate_succ_apply', ih, pow_succ']; rfl
        have hpow : ∀ r : ℕ, (σ^[r * k]) u = u := by
          intro r
          induction r with
          | zero => simp
          | succ r ih =>
            rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hpow_iter, pow_orderOf_eq_one]
            rfl
        -- Pick `r` so `r * k ≥ m`, then `n + r * k - m` maps `v` to `σ^[n] u`!
        have hle : m ≤ n + m * k := by nlinarith
        refine ⟨n + m * k - m, ?_⟩
        rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel hle,
          Function.iterate_add_apply, hpow m]
    let Orbs : Finset (Finset Cyc) := Finset.univ.image orb
    have hOrbs_disj : ∀ O₁ ∈ Orbs, ∀ O₂ ∈ Orbs, O₁ ≠ O₂ → Disjoint O₁ O₂ := by
      intro O₁ h1 O₂ h2 hne
      rcases Finset.mem_image.mp h1 with ⟨u₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨u₂, _, rfl⟩
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact hne ((horb_eq u₁ w hw1).symm.trans (horb_eq u₂ w hw2))
    have hOrbs_cover : Orbs.biUnion id = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, Orbs, Finset.mem_image, true_and]
      exact ⟨orb v, ⟨v, rfl⟩, horb_mem v⟩
    have hcard_eq : (Finset.univ : Finset Cyc).card = ∑ O ∈ Orbs, O.card := by
      have h := Finset.card_biUnion (s := Orbs) (t := id)
        (fun O₁ h1 O₂ h2 hne => hOrbs_disj O₁ h1 O₂ h2 hne)
      rw [hOrbs_cover] at h
      exact h
    have heven_all : ∀ O ∈ Orbs, Even O.card := by
      intro O hO
      rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩
      exact hall v
    have heven_sum : Even (∑ O ∈ Orbs, O.card) := by
      refine Finset.sum_induction (fun O : Finset Cyc => O.card) Even (fun _ _ ha hb => ha.add hb) ⟨0, rfl⟩ heven_all
    rw [← hcard_eq, Finset.card_univ, Fintype.card_coe] at heven_sum
    exact Nat.not_even_iff_odd.mpr hCyc_odd heven_sum
  rcases hex_odd_orb with ⟨v₀, hodd_orb⟩
  -- Let `k` be the least positive integer with `(σ^[k]) v₀ = v₀`:
  have hex_pos : ∃ n : ℕ, 0 < n ∧ (σ^[n]) v₀ = v₀ := by
    have hpow_iter : ∀ (m : ℕ) (x : Cyc), (σ^[m]) x = (σ ^ m) x := by
      intro m; induction m with
      | zero => intro x; rfl
      | succ m ih => intro x; rw [Function.iterate_succ_apply', ih, pow_succ']; rfl
    refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
    rw [hpow_iter, pow_orderOf_eq_one]; rfl
  let k : ℕ := Nat.find hex_pos
  have hk_spec : 0 < k ∧ (σ^[k]) v₀ = v₀ := Nat.find_spec hex_pos
  have hk_min : ∀ m : ℕ, 0 < m → m < k → (σ^[m]) v₀ ≠ v₀ := fun m hm hlt =>
    fun h => Nat.find_min hex_pos hlt ⟨hm, h⟩
  have hmod : ∀ n : ℕ, (σ^[n]) v₀ = (σ^[n % k]) v₀ := by
    intro n
    have hdiv : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
    have hmul : ∀ q : ℕ, (σ^[k * q]) v₀ = v₀ := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hk_spec.2]
    conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply, hmul]
  let f : Fin k → Pt d := fun r => ((σ^[r.val]) v₀).1
  have hfinj : Function.Injective f := by
    have haux : ∀ r₁ r₂ : Fin k, r₁.val < r₂.val → f r₁ ≠ f r₂ := by
      intro r₁ r₂ hlt hEq
      have hsub : (σ^[r₁.val]) v₀ = (σ^[r₂.val]) v₀ := Subtype.ext hEq
      have hdiff : (σ^[r₂.val - r₁.val]) v₀ = v₀ := by
        have h1 : (σ^[r₁.val]) ((σ^[r₂.val - r₁.val]) v₀) = (σ^[r₁.val]) v₀ := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, hsub]
        exact σ.injective.iterate r₁.val h1
      exact hk_min (r₂.val - r₁.val) (by omega) (by omega) hdiff
    intro r₁ r₂ hEq
    rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
    · exact (haux r₁ r₂ hlt hEq).elim
    · exact Fin.ext heq
    · exact (haux r₂ r₁ hgt hEq.symm).elim
  have horb_card : (Finset.univ.filter (fun w : Cyc => ∃ n : ℕ, (σ^[n]) v₀ = w)).card = k := by
    have hEq : Finset.univ.filter (fun w : Cyc => ∃ n : ℕ, (σ^[n]) v₀ = w) =
        Finset.univ.image (fun r : Fin k => (σ^[r.val]) v₀) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨⟨n % k, Nat.mod_lt n hk_spec.1⟩, (hmod n).symm⟩
      · rintro ⟨r, rfl⟩; exact ⟨r.val, rfl⟩
    rw [hEq, Finset.card_image_of_injective _ (fun r₁ r₂ h => hfinj (congrArg Subtype.val h)),
      Finset.card_univ, Fintype.card_fin]
  have hk_odd : Odd k := horb_card ▸ hodd_orb
  have hk_ge3 : 3 ≤ k := by
    have hne1 : k ≠ 1 := by
      intro h1
      have hfix : σ v₀ = v₀ := by simpa [h1] using hk_spec.2
      have harr := hσ_arr v₀
      rw [hfix] at harr
      exact harr.2.2.1 rfl
    rcases hk_odd with ⟨m, hm⟩
    omega
  refine ⟨k, f, hk_odd, hk_ge3, hfinj, fun r => (Finset.mem_sdiff.mp ((σ^[r.val]) v₀).2).1, fun r => ?_⟩
  have hstep : (σ^[(finSucc r).val]) v₀ = σ ((σ^[r.val]) v₀) := by
    simp only [finSucc]
    rw [← hmod (r.val + 1), Function.iterate_succ_apply']
  show shiftArrow K Q A F t ((σ^[r.val]) v₀).1 ((σ^[(finSucc r).val]) v₀).1
  rw [hstep]
  exact hσ_arr ((σ^[r.val]) v₀)

set_option maxHeartbeats 1600000 in
/-- Finite-sample counting bound underlying Theorem 1.2: for every finite `F ⊆ interior K`,
`∑ t ∈ F, (|W_A(t)| + o(t) - r(t)) / 2 ≤ |(F + A) \ (interior K + Q)|`. -/
theorem finite_integrated_bound (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Q C A : Finset (Fin d → ℝ)}
    (hQ : (Q : Set (Fin d → ℝ)) ⊆ frontier K)
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hDisj : Disjoint Q C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hAC : A ⊆ C)
    (F : Finset (Fin d → ℝ)) (hF : (F : Set (Fin d → ℝ)) ⊆ interior K) :
    ∑ t ∈ F,
      (((activeSet K Q A t).card +
        (oddComponentsCount (unblockedGraph K Q (activeSet K Q A t)) : ℝ) -
        (slotPenalty K Q A t : ℝ)) / 2) ≤
      (((F + A).filter (fun x => x ∉ interior K + (Q : Set (Fin d → ℝ)))).card : ℝ) := by
  have hA : (A : Set (Pt d)) ⊆ frontier K := (Finset.coe_subset.mpr hAC).trans hC
  have hDisjQA : Disjoint Q A := Disjoint.mono_right hAC hDisj
  have hTF_A : IsTriangleFree (compatGraph K A) := fun a b c hab hbc hac =>
    hTF ⟨a.1, hAC a.2⟩ ⟨b.1, hAC b.2⟩ ⟨c.1, hAC c.2⟩ hab hbc hac
  have hdig := lemma_midpoint_digraph hd hK hQ hA hDisjQA hTF_A hF
  -- Select all arrows on directed odd cycles in `D_F(t)` across `t ∈ F`:
  let S : Finset (Pt d × Pt d × Pt d) :=
    (F ×ˢ (A ×ˢ A)).filter (fun e => onOddCycleAt K Q A F e.1 e.2.1 e.2.2)
  have hS_sel : ∀ e ∈ S, isSelectableArrow K Q A F e.1 e.2.1 e.2.2 := fun e he => by
    have hp := Finset.mem_filter.mp he
    exact oddCycle_arrow_selectable (Finset.mem_product.mp hp.1).1 hp.2
  obtain ⟨RA⟩ := lemma_roles hd hK hQ hA hDisjQA hTF_A hF S hS_sel
  -- Predicate for an inactive start role `(y, true)` used or suppressed with target `p` at `u`:
  let usedOrSuppStart : Pt d → Pt d → Pt d → Prop := fun u y p =>
    (∃ e ∈ S, e.1 = u ∧ ¬ isTwoVertexPath K Q A F (RA.termS e) e.2.2 e.2.1 ∧
      RA.extRole e = (y, true) ∧ p = e.2.1) ∨
    (∃ e ∈ S, RA.termS e = u ∧ isTwoVertexPath K Q A F u e.2.2 e.2.1 ∧
      shiftArrow K Q A F e.1 e.2.2 y ∧ y ≠ e.2.1 ∧ p = e.2.2)
  -- Unique target `p` for each `(u, y)`:
  have hstart_unique : ∀ u ∈ F, ∀ y p₁ p₂,
      usedOrSuppStart u y p₁ → usedOrSuppStart u y p₂ → p₁ = p₂ := by
    intro u hu y p₁ p₂ h1 h2
    rcases h1 with ⟨e₁, he₁, ht₁, hnc₁, hext₁, rfl⟩ | ⟨e₁, he₁, hs₁, hc₁, ha₁, hne₁, rfl⟩
    · rcases h2 with ⟨e₂, he₂, ht₂, hnc₂, hext₂, rfl⟩ | ⟨e₂, he₂, hs₂, hc₂, ha₂, hne₂, rfl⟩
      · have hEq := RA.ext_inj e₁ he₁ e₂ he₂ (ht₁.trans ht₂.symm) hnc₁ hnc₂ (hext₁.trans hext₂.symm)
        rw [hEq]
      · exfalso
        exact (RA.supp_disj_ext u hu).1 e₁ he₁ ht₁ hnc₁ e₂ he₂ hs₂ hc₂ |>.2 y hne₂ ha₂ hext₁
    · rcases h2 with ⟨e₂, he₂, ht₂, hnc₂, hext₂, rfl⟩ | ⟨e₂, he₂, hs₂, hc₂, ha₂, hne₂, rfl⟩
      · exfalso
        exact (RA.supp_disj_ext u hu).1 e₂ he₂ ht₂ hnc₂ e₁ he₁ hs₁ hc₁ |>.2 y hne₁ ha₁ hext₂
      · have hEq := (RA.supp_disj_ext u hu).2 e₁ he₁ e₂ he₂ hs₁ hs₂ hc₁ hc₂
          (Or.inr ⟨y, hne₁, hne₂, ha₁, ha₂⟩)
        rw [hEq]
  -- Extra unused outputs `t + y` where `y ∈ I_A(t)`, `t + y ∉ U + Q`, and `usedOrSuppStart t y p`:
  let ExtraAt : Pt d → Finset (Pt d) := fun t =>
    (inactiveSet K Q A t).filter (fun y =>
      t + y ∉ interior K + (Q : Set (Pt d)) ∧
      ∃ p ∈ activeSet K Q A t, usedOrSuppStart t y p)
  let ExtraPairs : Finset (Pt d × Pt d) :=
    (F ×ˢ A).filter (fun p => p.2 ∈ ExtraAt p.1)
  let ExtraOut : Finset (Pt d) := ExtraPairs.image (fun p => p.1 + p.2)
  let ActOut : Finset (Pt d) := activeOutputsGen K Q A F
  let OutAll : Finset (Pt d) :=
    (F + A).filter (fun x => x ∉ interior K + (Q : Set (Pt d)))
  have hExtra_prop : ∀ t ∈ F, ∀ y ∈ ExtraAt t,
      y ∈ A ∧ y ∈ inactiveSet K Q A t ∧ t + y ∉ interior K + (Q : Set (Pt d)) ∧
      t + y ∉ interior K + ((A.erase y : Finset (Pt d)) : Set (Pt d)) := by
    intro t ht y hy
    rcases Finset.mem_filter.mp hy with ⟨hyI, hnotQ, p, hpW, hus⟩
    have hyA : y ∈ A := by simp only [inactiveSet, Finset.mem_filter] at hyI; exact hyI.1
    have hextra := RA.inactive_start_extra t ht y hyI p hpW hus
    exact ⟨hyA, hyI, hnotQ, hextra.2.2.1⟩
  have hAct_sub : ActOut ⊆ OutAll := by
    intro x hx
    simp only [ActOut, activeOutputsGen, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product] at hx
    rcases hx with ⟨⟨t, i⟩, ⟨⟨htF, hiA⟩, hiW⟩, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.add_mem_add htF hiA, hdig.1 t htF i hiW⟩
  have hExtra_sub : ExtraOut ⊆ OutAll := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨t, y⟩, hp, rfl⟩
    have htF : t ∈ F := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hprop := hExtra_prop t htF y (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.add_mem_add htF hprop.1, hprop.2.2.1⟩
  have hDisj_Act_Extra : Disjoint ActOut ExtraOut := by
    rw [Finset.disjoint_left]
    intro x hxA hxE
    simp only [ActOut, activeOutputsGen, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product] at hxA
    rcases hxA with ⟨⟨t₁, i⟩, ⟨⟨ht₁, hiA⟩, hiW⟩, rfl⟩
    rcases Finset.mem_image.mp hxE with ⟨⟨t₂, y⟩, hp, hEq⟩
    have ht₂ : t₂ ∈ F := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hprop := hExtra_prop t₂ ht₂ y (Finset.mem_filter.mp hp).2
    by_cases hiy : i = y
    · subst hiy
      have htEq : t₁ = t₂ := add_right_cancel hEq.symm
      subst htEq
      simp only [activeSet, Finset.mem_sdiff] at hiW
      exact hiW.2 hprop.2.1
    · refine hprop.2.2.2 (Set.mem_add.mpr ⟨t₁, hF ht₁, i, ?_, hEq.symm⟩)
      simp only [Finset.mem_coe, Finset.mem_erase]
      exact ⟨hiy, hiA⟩
  have hExtra_inj : Set.InjOn (fun p : Pt d × Pt d => p.1 + p.2) ExtraPairs := by
    intro p₁ hp₁ p₂ hp₂ hEq
    have ht₁ : p₁.1 ∈ F := (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1
    have ht₂ : p₂.1 ∈ F := (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1
    have h1 := hExtra_prop p₁.1 ht₁ p₁.2 (Finset.mem_filter.mp hp₁).2
    have h2 := hExtra_prop p₂.1 ht₂ p₂.2 (Finset.mem_filter.mp hp₂).2
    by_cases hy : p₁.2 = p₂.2
    · dsimp only at hEq
      rw [hy] at hEq
      exact Prod.ext (add_right_cancel hEq) hy
    · exfalso
      refine h1.2.2.2 (Set.mem_add.mpr ⟨p₂.1, hF ht₂, p₂.2, ?_, hEq.symm⟩)
      simp only [Finset.mem_coe, Finset.mem_erase]
      exact ⟨Ne.symm hy, h2.1⟩
  have hExtraPairs_card : ExtraPairs.card = ∑ t ∈ F, (ExtraAt t).card := by
    have hEq : ExtraPairs = F.biUnion (fun t => (ExtraAt t).image (fun y => (t, y))) := by
      ext ⟨t, y⟩
      simp only [ExtraPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨htF, _⟩, hy⟩; exact ⟨t, htF, y, hy, rfl⟩
      · rintro ⟨t', ht', y', hy', hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact ⟨⟨ht', (hExtra_prop t' ht' y' hy').1⟩, hy'⟩
    rw [hEq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    · intro t₁ _ t₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq'⟩
      exact hne (Prod.mk.inj hEq').1.symm
  have hOut_ge : 2 * OutAll.card ≥
      ∑ t ∈ F, ((activeSet K Q A t).card + numDirectedPaths K Q A F t + 2 * (ExtraAt t).card) := by
    have h1 : ActOut.card + ExtraOut.card ≤ OutAll.card := by
      rw [← Finset.card_union_of_disjoint hDisj_Act_Extra]
      exact Finset.card_le_card (Finset.union_subset hAct_sub hExtra_sub)
    have h2 : ExtraOut.card = ∑ t ∈ F, (ExtraAt t).card := by
      rw [Finset.card_image_of_injOn hExtra_inj, hExtraPairs_card]
    have h3 := two_mul_activeOutputs_eq hd hK hQ hA hDisjQA hTF_A hF
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← h2]
    have h3' : 2 * ActOut.card =
        ∑ t ∈ F, (activeSet K Q A t).card + ∑ t ∈ F, numDirectedPaths K Q A F t := by
      rw [← Finset.sum_add_distrib]; exact h3
    omega
  -- Reallocate charged 2-vertex paths from `termS e` back to `e.1`:
  let isCharging : Pt d × Pt d × Pt d → Prop :=
    fun e => isTwoVertexPath K Q A F (RA.termS e) e.2.2 e.2.1
  let ChargedAt : Pt d → Finset (Pt d) := fun t =>
    (activeSet K Q A t).filter (fun b =>
      ∃ e ∈ S, RA.termS e = t ∧ isTwoVertexPath K Q A F t e.2.2 e.2.1 ∧ e.2.2 = b)
  let UnchargedAt : Pt d → Finset (Pt d) := fun t =>
    (activeSet K Q A t).filter (fun b =>
      isPathStart K Q A F t b ∧
      ¬ ∃ e ∈ S, RA.termS e = t ∧ isTwoVertexPath K Q A F t e.2.2 e.2.1 ∧ e.2.2 = b)
  let TransFrom : Pt d → Finset (Pt d × Pt d × Pt d) := fun t =>
    S.filter (fun e => e.1 = t ∧ isCharging e)
  have hpath_split : ∀ t ∈ F, numDirectedPaths K Q A F t = (UnchargedAt t).card + (ChargedAt t).card := by
    intro t _ht
    unfold numDirectedPaths
    have hdisj : Disjoint (UnchargedAt t) (ChargedAt t) := by
      rw [Finset.disjoint_left]
      intro b h1 h2
      exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
    have hunion : UnchargedAt t ∪ ChargedAt t = (activeSet K Q A t).filter (fun i => isPathStart K Q A F t i) := by
      ext b
      simp only [UnchargedAt, ChargedAt, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hb, hs, _⟩ | ⟨hb, e, _, _, h2v, rfl⟩)
        · exact ⟨hb, hs⟩
        · exact ⟨hb, hb, h2v.2.1⟩
      · rintro ⟨hb, hs⟩
        by_cases hc : ∃ e ∈ S, RA.termS e = t ∧ isTwoVertexPath K Q A F t e.2.2 e.2.1 ∧ e.2.2 = b
        · exact Or.inr ⟨hb, hc⟩
        · exact Or.inl ⟨hb, hs, hc⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hcharge_sum : ∑ t ∈ F, (ChargedAt t).card = ∑ t ∈ F, (TransFrom t).card := by
    -- Both equal `(S.filter isCharging).card`!
    have hLHS : ∑ t ∈ F, (ChargedAt t).card = (S.filter isCharging).card := by
      have hfib : ∀ t ∈ F, (ChargedAt t).card = (S.filter (fun e => RA.termS e = t ∧ isCharging e)).card := by
        intro t _ht
        refine Finset.card_bij (fun b hb => Classical.choose (Finset.mem_filter.mp hb).2) ?_ ?_ ?_
        · intro b hb
          rcases Classical.choose_spec (Finset.mem_filter.mp hb).2 with ⟨heS, hts, h2v, _⟩
          refine Finset.mem_filter.mpr ⟨heS, hts, ?_⟩
          show isTwoVertexPath K Q A F (RA.termS _) _ _
          rw [hts]; exact h2v
        · intro b₁ hb₁ b₂ hb₂ hEq
          have h1 := (Classical.choose_spec (Finset.mem_filter.mp hb₁).2).2.2.2
          have h2 := (Classical.choose_spec (Finset.mem_filter.mp hb₂).2).2.2.2
          rw [← h1, ← h2, hEq]
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨heS, hts, hch⟩
          have h2v : isTwoVertexPath K Q A F t e.2.2 e.2.1 := hts ▸ hch
          have hbW : e.2.2 ∈ activeSet K Q A t := h2v.1.2.1
          have hbC : e.2.2 ∈ ChargedAt t := Finset.mem_filter.mpr ⟨hbW, e, heS, hts, h2v, rfl⟩
          refine ⟨e.2.2, hbC, ?_⟩
          rcases Classical.choose_spec (Finset.mem_filter.mp hbC).2 with ⟨he'S, hts', h2v', hbEq⟩
          have h2v'_arr := h2v'.1
          rw [hbEq] at h2v'_arr
          have haEq : (Classical.choose (Finset.mem_filter.mp hbC).2).2.1 = e.2.1 :=
            hdig.2.2.2.2.1 t _ht e.2.2 _ _ h2v'_arr h2v.1
          exact RA.charge_inj _ he'S e heS (by rw [hts']; exact h2v') hch
            (hts'.trans hts.symm) hbEq haEq
      rw [Finset.sum_congr rfl hfib]
      have hbi : (S.filter isCharging) =
          F.biUnion (fun t => S.filter (fun e => RA.termS e = t ∧ isCharging e)) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨heS, hch⟩; exact ⟨RA.termS e, (RA.term_spec e heS).2.1, heS, rfl, hch⟩
        · rintro ⟨_, _, heS, _, hch⟩; exact ⟨heS, hch⟩
      rw [hbi, Finset.card_biUnion]
      intro t₁ _ t₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    have hRHS : ∑ t ∈ F, (TransFrom t).card = (S.filter isCharging).card := by
      have hbi : (S.filter isCharging) = F.biUnion TransFrom := by
        ext e
        simp only [TransFrom, Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨heS, hch⟩
          exact ⟨e.1, (Finset.mem_product.mp (Finset.mem_filter.mp heS).1).1, heS, rfl, hch⟩
        · rintro ⟨_, _, heS, _, hch⟩; exact ⟨heS, hch⟩
      rw [hbi, Finset.card_biUnion]
      intro t₁ _ t₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
    exact hLHS.trans hRHS.symm
  -- Core per-input bound at every `t ∈ F`:
  -- `oddComponentsCount H_t ≤ slotPenalty K Q A t + (UnchargedAt t).card + (TransFrom t).card + (ExtraAt t).card`!
  have hper_t : ∀ t ∈ F,
      oddComponentsCount (unblockedGraph K Q (activeSet K Q A t)) ≤
        slotPenalty K Q A t + (UnchargedAt t).card + (TransFrom t).card + (ExtraAt t).card := by
    intro t ht
    let W := activeSet K Q A t
    let Ht := unblockedGraph K Q W
    let compOf : Ht.ConnectedComponent → Finset (Pt d) := fun c =>
      W.filter (fun x => ∃ hx : x ∈ W, (⟨x, hx⟩ : W) ∈ c.supp)
    have hcomp_mem : ∀ c : Ht.ConnectedComponent, compOf c ∈ compVertexSets Ht := fun c =>
      ⟨c, fun x => by
        simp only [compOf, Finset.mem_filter]
        exact ⟨fun h => h.2, fun ⟨hx, hs⟩ => ⟨hx, hx, hs⟩⟩⟩
    have hcomp_inj : Function.Injective compOf := by
      intro c₁ c₂ hEq
      obtain ⟨u, hu⟩ := c₁.nonempty_supp
      have h1 : u.1 ∈ compOf c₁ := Finset.mem_filter.mpr ⟨u.2, u.2, hu⟩
      rw [hEq] at h1
      exact hu.symm.trans (Finset.mem_filter.mp h1).2.choose_spec
    have hcomp_card : ∀ c : Ht.ConnectedComponent, (compOf c).card = c.supp.ncard := by
      intro c
      have h1 : (compOf c).card = (Finset.univ.filter (fun u : W => u ∈ c.supp)).card := by
        refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
        · intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.choose_spec⟩
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro u hu
          exact ⟨u.1, Finset.mem_filter.mpr ⟨u.2, u.2, (Finset.mem_filter.mp hu).2⟩, rfl⟩
      rw [h1, ← Set.ncard_coe_finset]
      congr 1; ext u; simp
    let OddComps : Finset (Finset (Pt d)) :=
      (Finset.univ.filter (fun c : Ht.ConnectedComponent => Odd c.supp.ncard)).image compOf
    have hOddComps_card : OddComps.card = oddComponentsCount Ht := by
      rw [Finset.card_image_of_injective _ hcomp_inj]
      unfold oddComponentsCount
      rw [← Set.ncard_coe_finset]
      congr 1; ext c; simp
    -- Paid vs unpaid odd components:
    let isPaid : Finset (Pt d) → Prop := fun J =>
      (∃ b ∈ UnchargedAt t, b ∈ J) ∨
      (∃ e ∈ TransFrom t, e.2.1 ∈ J) ∨
      (∃ y ∈ ExtraAt t, ∃ p ∈ J, usedOrSuppStart t y p)
    let Paid := OddComps.filter isPaid
    let Unpaid := OddComps.filter (fun J => ¬ isPaid J)
    have hsplit_O : OddComps.card = Unpaid.card + Paid.card := by
      rw [add_comm]
      exact (Finset.card_filter_add_card_filter_not isPaid).symm
    -- Every vertex of `W` belongs to a unique `J ∈ OddComps` (at most one):
    have hdisj_O : ∀ J₁ ∈ OddComps, ∀ J₂ ∈ OddComps, J₁ ≠ J₂ → Disjoint J₁ J₂ := by
      intro J₁ h1 J₂ h2 hne
      rcases Finset.mem_image.mp h1 with ⟨c₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨c₂, _, rfl⟩
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne (congrArg compOf ((Finset.mem_filter.mp hx1).2.choose_spec.symm.trans
        (Finset.mem_filter.mp hx2).2.choose_spec))
    have hPaid_le : Paid.card ≤ (UnchargedAt t).card + (TransFrom t).card + (ExtraAt t).card := by
      let P1 := OddComps.filter (fun J => ∃ b ∈ UnchargedAt t, b ∈ J)
      let P2 := OddComps.filter (fun J => ∃ e ∈ TransFrom t, e.2.1 ∈ J)
      let P3 := OddComps.filter (fun J => ∃ y ∈ ExtraAt t, ∃ p ∈ J, usedOrSuppStart t y p)
      have hPsub : Paid ⊆ P1 ∪ P2 ∪ P3 := by
        intro J hJ
        rcases Finset.mem_filter.mp hJ with ⟨hJO, h1 | h2 | h3⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hJO, h1⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hJO, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hJO, h3⟩)
      have hP1 : P1.card ≤ (UnchargedAt t).card := by
        refine Finset.card_le_card_of_injOn (fun J => if h : ∃ b ∈ UnchargedAt t, b ∈ J then Classical.choose h else 0)
          (fun J hJ => by
            have h := (Finset.mem_filter.mp hJ).2
            simp only [dif_pos h]; exact (Classical.choose_spec h).1)
          (fun J₁ h1 J₂ h2 hEq => by
            have he1 := (Finset.mem_filter.mp h1).2
            have he2 := (Finset.mem_filter.mp h2).2
            simp only [dif_pos he1, dif_pos he2] at hEq
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj_O J₁ (Finset.mem_filter.mp h1).1 J₂ (Finset.mem_filter.mp h2).1 hne)
              (Classical.choose_spec he1).2 (hEq ▸ (Classical.choose_spec he2).2))
      have hP2 : P2.card ≤ (TransFrom t).card := by
        refine Finset.card_le_card_of_injOn (fun J => if h : ∃ e ∈ TransFrom t, e.2.1 ∈ J then Classical.choose h else (0, 0, 0))
          (fun J hJ => by
            have h := (Finset.mem_filter.mp hJ).2
            simp only [dif_pos h]; exact (Classical.choose_spec h).1)
          (fun J₁ h1 J₂ h2 hEq => by
            have he1 := (Finset.mem_filter.mp h1).2
            have he2 := (Finset.mem_filter.mp h2).2
            simp only [dif_pos he1, dif_pos he2] at hEq
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj_O J₁ (Finset.mem_filter.mp h1).1 J₂ (Finset.mem_filter.mp h2).1 hne)
              (Classical.choose_spec he1).2 (hEq ▸ (Classical.choose_spec he2).2))
      have hP3 : P3.card ≤ (ExtraAt t).card := by
        refine Finset.card_le_card_of_injOn
          (fun J => if h : ∃ y ∈ ExtraAt t, ∃ p ∈ J, usedOrSuppStart t y p then Classical.choose h else 0)
          (fun J hJ => by
            have h := (Finset.mem_filter.mp hJ).2
            simp only [dif_pos h]; exact (Classical.choose_spec h).1)
          (fun J₁ h1 J₂ h2 hEq => by
            have he1 := (Finset.mem_filter.mp h1).2
            have he2 := (Finset.mem_filter.mp h2).2
            simp only [dif_pos he1, dif_pos he2] at hEq
            rcases (Classical.choose_spec he1).2 with ⟨p₁, hp₁J, hus₁⟩
            rcases (Classical.choose_spec he2).2 with ⟨p₂, hp₂J, hus₂⟩
            rw [← hEq] at hus₂
            have hpEq := hstart_unique t ht _ p₁ p₂ hus₁ hus₂
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj_O J₁ (Finset.mem_filter.mp h1).1 J₂ (Finset.mem_filter.mp h2).1 hne)
              hp₁J (hpEq ▸ hp₂J))
      calc
        Paid.card ≤ (P1 ∪ P2 ∪ P3).card := Finset.card_le_card hPsub
        _ ≤ (P1 ∪ P2).card + P3.card := Finset.card_union_le _ _
        _ ≤ P1.card + P2.card + P3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (UnchargedAt t).card + (TransFrom t).card + (ExtraAt t).card := by omega
    -- Show `Unpaid.card ≤ slotPenalty K Q A t` by constructing a `ValidSlotAssignment` on `Unpaid`!
    have hUnpaid_le : Unpaid.card ≤ slotPenalty K Q A t := by
      -- Step A: `stepBack` partial injection on `Role d` at `t`:
      let hasChargedAt : Role d → Prop := fun ρ =>
        ∃ e ∈ S, RA.termS e = t ∧ isTwoVertexPath K Q A F t e.2.2 e.2.1 ∧
          if ρ.2 then ρ.1 = e.2.2 else ρ.1 = e.2.1
      have hstep_ex : ∀ ρ : Role d, hasChargedAt ρ →
          ∃ ρ' : Role d, ρ'.2 = ρ.2 ∧
            ∃ e ∈ S, RA.termS e = t ∧ isTwoVertexPath K Q A F t e.2.2 e.2.1 ∧
              if ρ.2 then
                ρ.1 = e.2.2 ∧ ρ'.1 ≠ e.2.1 ∧ shiftArrow K Q A F e.1 e.2.2 ρ'.1 ∧
                hasRole K Q A F t ρ' ∧ AreCompatible K e.2.2 ρ'.1 ∧ (∀ q ∈ Q, e.2.2 + ρ'.1 - q ∉ K)
              else
                ρ.1 = e.2.1 ∧ ρ'.1 ≠ e.2.2 ∧ shiftArrow K Q A F e.1 ρ'.1 e.2.1 ∧
                hasRole K Q A F t ρ' ∧ AreCompatible K ρ'.1 e.2.1 ∧ (∀ q ∈ Q, ρ'.1 + e.2.1 - q ∉ K) := by
        intro ρ ⟨e, heS, hts, h2v, hmatch⟩
        have hsel := hS_sel e heS
        have hsupp := RA.supp_spec e heS (hts.symm ▸ h2v)
        cases hdir : ρ.2
        · simp only [hdir, Bool.false_eq_true, ite_false] at hmatch
          rcases hsel.2.2.1 with ⟨x, hxb, hxa⟩
          have hsx := hsupp.1 x hxb hxa
          rw [hts] at hsx
          exact ⟨(x, false), rfl, e, heS, hts, h2v, by
            simp only [Bool.false_eq_true, ite_false]
            exact ⟨hmatch, hxb, hxa, hsx.1, hsx.2.1, hsx.2.2.1⟩⟩
        · simp only [hdir, ite_true] at hmatch
          rcases hsel.2.2.2 with ⟨z, hza, hbz⟩
          have hsz := hsupp.2 z hza hbz
          rw [hts] at hsz
          exact ⟨(z, true), rfl, e, heS, hts, h2v, by
            simp only [ite_true]
            exact ⟨hmatch, hza, hbz, hsz.1, hsz.2.1, hsz.2.2.1⟩⟩
      let stepBack : Role d → Option (Role d) := fun ρ =>
        if h : hasChargedAt ρ then some (Classical.choose (hstep_ex ρ h)) else none
      have hstep_inj : ∀ ρ₁ ρ₂ ρ', stepBack ρ₁ = some ρ' → stepBack ρ₂ = some ρ' → ρ₁ = ρ₂ := by
        intro ρ₁ ρ₂ ρ' h1 h2
        have hc1 : hasChargedAt ρ₁ := by
          by_contra hc; simp [stepBack, hc] at h1
        have hc2 : hasChargedAt ρ₂ := by
          by_contra hc; simp [stepBack, hc] at h2
        simp only [stepBack, dif_pos hc1, Option.some.injEq] at h1
        simp only [stepBack, dif_pos hc2, Option.some.injEq] at h2
        have hs1 := Classical.choose_spec (hstep_ex ρ₁ hc1)
        have hs2 := Classical.choose_spec (hstep_ex ρ₂ hc2)
        rw [h1] at hs1; rw [h2] at hs2
        rcases hs1 with ⟨hdir1, e₁, he₁, hts₁, h2v₁, hbody₁⟩
        rcases hs2 with ⟨hdir2, e₂, he₂, hts₂, h2v₂, hbody₂⟩
        have hdir : ρ₁.2 = ρ₂.2 := hdir1.symm.trans hdir2
        cases hd' : ρ₁.2
        · have hd2 : ρ₂.2 = false := hdir.symm.trans hd'
          simp only [hd', Bool.false_eq_true, ite_false] at hbody₁
          simp only [hd2, Bool.false_eq_true, ite_false] at hbody₂
          have heEq := (RA.supp_disj_ext t ht).2 e₁ he₁ e₂ he₂ hts₁ hts₂ h2v₁ h2v₂
            (Or.inl ⟨ρ'.1, hbody₁.2.1, hbody₂.2.1, hbody₁.2.2.1, hbody₂.2.2.1⟩)
          exact Prod.ext (hbody₁.1.trans ((congrArg (fun e => e.2.1) heEq).trans hbody₂.1.symm)) hdir
        · have hd2 : ρ₂.2 = true := hdir.symm.trans hd'
          simp only [hd', ite_true] at hbody₁
          simp only [hd2, ite_true] at hbody₂
          have heEq := (RA.supp_disj_ext t ht).2 e₁ he₁ e₂ he₂ hts₁ hts₂ h2v₁ h2v₂
            (Or.inr ⟨ρ'.1, hbody₁.2.1, hbody₂.2.1, hbody₁.2.2.1, hbody₂.2.2.1⟩)
          exact Prod.ext (hbody₁.1.trans ((congrArg (fun e => e.2.2) heEq).trans hbody₂.1.symm)) hdir
      have hstep_ne_ext : ∀ ρ : Role d, ∀ e ∈ S, e.1 = t → ¬ isCharging e →
          stepBack ρ ≠ some (RA.extRole e) := by
        intro ρ e heS htEq hnc hEq
        have hc : hasChargedAt ρ := by by_contra hc; simp [stepBack, hc] at hEq
        simp only [stepBack, dif_pos hc, Option.some.injEq] at hEq
        have hs := Classical.choose_spec (hstep_ex ρ hc)
        rw [hEq] at hs
        rcases hs with ⟨hdir, e₂, he₂, hts₂, h2v₂, hbody⟩
        cases hd' : ρ.2
        · simp only [hd', Bool.false_eq_true, ite_false] at hbody
          have hpair : RA.extRole e = ((RA.extRole e).1, false) :=
            Prod.ext rfl (hdir.trans hd')
          exact (RA.supp_disj_ext t ht).1 e heS htEq hnc e₂ he₂ hts₂ h2v₂ |>.1
            (RA.extRole e).1 hbody.2.1 hbody.2.2.1 hpair
        · simp only [hd', ite_true] at hbody
          have hpair : RA.extRole e = ((RA.extRole e).1, true) :=
            Prod.ext rfl (hdir.trans hd')
          exact (RA.supp_disj_ext t ht).1 e heS htEq hnc e₂ he₂ hts₂ h2v₂ |>.2
            (RA.extRole e).1 hbody.2.1 hbody.2.2.1 hpair
      -- Helper: for `J ∈ Unpaid`, every active role `ρ` in `J` has `hasChargedAt ρ`,
      -- and `stepBack ρ` either stays in `J` or lands in an eligible inactive slot for `J`!
      have hUnpaid_closed : ∀ J ∈ Unpaid, ∀ u ∈ J, ∀ v : Pt d,
          (shiftArrow K Q A F t u v → v ∈ J) ∧ (shiftArrow K Q A F t v u → v ∈ J) := by
        intro J hJU u huJ v
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hJU).1 with ⟨c, _, rfl⟩
        have huW := (Finset.mem_filter.mp huJ).1
        have huc := (Finset.mem_filter.mp huJ).2.choose_spec
        constructor
        · intro huv
          have hvW : v ∈ W := huv.1
          have hadj : Ht.Adj ⟨u, huW⟩ ⟨v, hvW⟩ := hdig.2.2.2.2.2 t ht u v huv
          have hvc : Ht.connectedComponentMk ⟨v, hvW⟩ = c :=
            (SimpleGraph.ConnectedComponent.sound hadj.symm.reachable).trans huc
          exact Finset.mem_filter.mpr ⟨hvW, hvW, hvc⟩
        · intro hvu
          have hvW : v ∈ W := hvu.2.1
          have hadj : Ht.Adj ⟨v, hvW⟩ ⟨u, huW⟩ := hdig.2.2.2.2.2 t ht v u hvu
          have hvc : Ht.connectedComponentMk ⟨v, hvW⟩ = c :=
            (SimpleGraph.ConnectedComponent.sound hadj.reachable).trans huc
          exact Finset.mem_filter.mpr ⟨hvW, hvW, hvc⟩
      have hUnpaid_starts : ∀ J ∈ Unpaid, ∀ u ∈ J, (∀ v, ¬ shiftArrow K Q A F t v u) →
          ∃ w ∈ J, isTwoVertexPath K Q A F t u w ∧
            ∃ e ∈ S, RA.termS e = t ∧ e.2.2 = u ∧ e.2.1 = w := by
        intro J hJU u huJ hno
        have huW : u ∈ W := by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hJU).1 with ⟨c, _, rfl⟩
          exact (Finset.mem_filter.mp huJ).1
        have hnotPaid := (Finset.mem_filter.mp hJU).2
        have hcharged : ∃ e ∈ S, RA.termS e = t ∧ isTwoVertexPath K Q A F t e.2.2 e.2.1 ∧ e.2.2 = u := by
          by_contra hnc
          exact hnotPaid (Or.inl ⟨u, Finset.mem_filter.mpr ⟨huW, ⟨huW, hno⟩, hnc⟩, huJ⟩)
        rcases hcharged with ⟨e, heS, hts, h2v, huEq⟩
        rw [huEq] at h2v
        exact ⟨e.2.1, (hUnpaid_closed J hJU u huJ e.2.1).1 h2v.1, h2v, e, heS, hts, huEq, rfl⟩
      have hUnpaid_ends : ∀ J ∈ Unpaid, ∀ u ∈ J, (∀ v, ¬ shiftArrow K Q A F t u v) →
          ∃ w ∈ J, isTwoVertexPath K Q A F t w u ∧
            ∃ e ∈ S, RA.termS e = t ∧ e.2.2 = w ∧ e.2.1 = u := by
        intro J hJU u huJ hno
        -- Walk backwards in `J` until a path start (cannot loop because `u` has no outgoing arrow!):
        have hex_start : ∃ (m : ℕ) (g : ℕ → Pt d), g 0 = u ∧
            (∀ i ≤ m, g i ∈ J) ∧ (∀ i < m, shiftArrow K Q A F t (g (i + 1)) (g i)) ∧
            (∀ v, ¬ shiftArrow K Q A F t v (g m)) := by
          -- Induction on remaining bound `J.card`:
          have hwalk : ∀ n : ℕ, ∃ (m : ℕ) (g : ℕ → Pt d),
              m ≤ n ∧ g 0 = u ∧ (∀ i ≤ m, g i ∈ J) ∧
              (∀ i < m, shiftArrow K Q A F t (g (i + 1)) (g i)) ∧
              (m = n ∨ ∀ v, ¬ shiftArrow K Q A F t v (g m)) := by
            intro n
            induction n with
            | zero => exact ⟨0, fun _ => u, le_rfl, rfl, fun _ _ => huJ, fun _ h => (Nat.not_lt_zero _ h).elim, Or.inl rfl⟩
            | succ n ih =>
              rcases ih with ⟨m, g, hmn, hg0, hgJ, hgarr, hterm | hstop⟩
              · by_cases hex : ∃ v, shiftArrow K Q A F t v (g m)
                · rcases hex with ⟨v, hv⟩
                  let g' : ℕ → Pt d := fun i => if i ≤ m then g i else v
                  refine ⟨m + 1, g', by omega, by simp [g', hg0], ?_, ?_, Or.inl (by omega)⟩
                  · intro i hi
                    by_cases him : i ≤ m
                    · simp [g', him, hgJ i him]
                    · simp [g', him]; exact (hUnpaid_closed J hJU (g m) (hgJ m le_rfl) v).2 hv
                  · intro i hi
                    by_cases him : i < m
                    · have h1 : i ≤ m := him.le
                      have h2 : i + 1 ≤ m := him
                      simp [g', h1, h2, hgarr i him]
                    · have himEq : i = m := by omega
                      subst himEq
                      simp [g', hv]
                · push Not at hex
                  exact ⟨m, g, by omega, hg0, hgJ, hgarr, Or.inr hex⟩
              · exact ⟨m, g, by omega, hg0, hgJ, hgarr, Or.inr hstop⟩
          rcases hwalk J.card with ⟨m, g, hle, hg0, hgJ, hgarr, hEq | hstop⟩
          · -- If `m = J.card`, `g 0, ..., g J.card` has a repeat (pigeonhole), contradicting `hno`!
            exfalso
            have hnotinj : ¬ Set.InjOn g (Finset.range (J.card + 1)) := by
              intro hinj
              have hcard := Finset.card_image_of_injOn hinj
              have hsub : (Finset.range (J.card + 1)).image g ⊆ J := by
                intro x hx
                rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
                exact hgJ i (by rw [Finset.mem_range] at hi; omega)
              have hle' := Finset.card_le_card hsub
              rw [hcard, Finset.card_range] at hle'
              omega
            unfold Set.InjOn at hnotinj
            push Not at hnotinj
            rcases hnotinj with ⟨i, hi, j, hj, hgEq, hij⟩
            rw [Finset.mem_coe, Finset.mem_range] at hi hj
            wlog hlt : i < j generalizing i j
            · exact this j hj i hi hgEq.symm hij.symm (by omega)
            -- Descend both `i` and `j` by `i` steps using `hout` (`outDeg ≤ 1`) to get `g (j - i) = g 0 = u`!
            have hdesc : ∀ r ≤ i, g (j - r) = g (i - r) := by
              intro r hr
              induction r with
              | zero => simpa using hgEq.symm
              | succ r ih =>
                have hr' : r ≤ i := by omega
                have h1 := hgarr (j - (r + 1)) (by omega)
                have h2 := hgarr (i - (r + 1)) (by omega)
                have hje : j - (r + 1) + 1 = j - r := by omega
                have hie : i - (r + 1) + 1 = i - r := by omega
                rw [hje] at h1; rw [hie] at h2
                rw [ih hr'] at h1
                exact hdig.2.2.2.2.1 t ht (g (i - r)) _ _ h1 h2
            have h0 : g (j - i) = u := by
              have := hdesc i le_rfl
              simpa [hg0] using this
            have harr := hgarr (j - i - 1) (by omega)
            have hje : j - i - 1 + 1 = j - i := by omega
            rw [hje, h0] at harr
            exact hno (g (j - i - 1)) harr
          · exact ⟨m, g, hg0, hgJ, hgarr, hstop⟩
        rcases hex_start with ⟨m, g, hg0, hgJ, hgarr, hstop⟩
        obtain ⟨w, hwJ, h2v, e, heS, hts, he2, he1⟩ := hUnpaid_starts J hJU (g m) (hgJ m le_rfl) hstop
        cases m with
        | zero =>
          rw [hg0] at h2v
          exact (hno w h2v.1).elim
        | succ m' =>
          have hlast := hgarr m' (Nat.lt_succ_self m')
          have hweq : w = g m' := hdig.2.2.2.2.1 t ht (g (m' + 1)) w (g m') h2v.1 hlast
          cases m' with
          | zero =>
            rw [hg0] at hweq
            subst hweq
            exact ⟨g 1, hgJ 1 le_rfl, h2v, e, heS, hts, he2, he1⟩
          | succ m'' =>
            have hprev := hgarr m'' (by omega)
            rw [← hweq] at hprev
            exact (h2v.2.2 (g m'') hprev).elim
      have hUnpaid_hasCharged : ∀ J ∈ Unpaid, ∀ ρ : Role d,
          ρ.1 ∈ J → hasRole K Q A F t ρ → hasChargedAt ρ := by
        intro J hJU ρ hρJ hrole
        have hW : ρ.1 ∈ W := by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hJU).1 with ⟨c, _, rfl⟩
          exact (Finset.mem_filter.mp hρJ).1
        have hnotI : ρ.1 ∉ inactiveSet K Q A t := by
          simp only [W, activeSet, Finset.mem_sdiff] at hW; exact hW.2
        have hpath := hrole.2.resolve_left hnotI
        cases hdir : ρ.2
        · simp only [hdir, Bool.false_eq_true, ite_false] at hpath
          obtain ⟨w, _, h2v, e, heS, hts, he2, he1⟩ := hUnpaid_ends J hJU ρ.1 hρJ hpath.2
          exact ⟨e, heS, hts, he2.symm ▸ he1.symm ▸ h2v, by simp [hdir, he1]⟩
        · simp only [hdir, ite_true] at hpath
          obtain ⟨w, _, h2v, e, heS, hts, he2, he1⟩ := hUnpaid_starts J hJU ρ.1 hρJ hpath.2
          exact ⟨e, heS, hts, he2.symm ▸ he1.symm ▸ h2v, by simp [hdir, he2]⟩
      -- Helper: following `stepBack` iteratively from any role in `A × Bool` exits into `none`!
      let iterStep : ℕ → Role d → Option (Role d) := fun n ρ =>
        Nat.recOn n (some ρ) (fun _ acc => acc.bind stepBack)
      -- For every `J ∈ Unpaid`, pick an odd cycle `O_J`, map each arrow `e` of `O_J` to the final
      -- role of `iterStep` starting from `RA.extRole e`!
      have hexit_of_ext : ∀ J ∈ Unpaid, ∀ e ∈ S, e.1 = t → e.2.1 ∈ J →
          ∃ (n : ℕ) (ρ_end : Role d),
            iterStep n (RA.extRole e) = some ρ_end ∧
            stepBack ρ_end = none ∧
            SlotEligible K Q A t J ρ_end := by
        intro J hJU e heS htEq heJ
        have hnc : ¬ isCharging e := fun hch =>
          (Finset.mem_filter.mp hJU).2 (Or.inr (Or.inl ⟨e, Finset.mem_filter.mpr ⟨heS, htEq, hch⟩, heJ⟩))
        have hext := RA.ext_spec e heS hnc
        dsimp only at hext
        rw [htEq] at hext
        -- Every step along `iterStep` starting at `RA.extRole e` either has `ρ.1 ∈ J` (and `hasRole`)
        -- OR is the first exit into `inactiveSet` (and `SlotEligible` for `J`)!
        have hstep_prop : ∀ n ρ, iterStep n (RA.extRole e) = some ρ →
            (ρ.1 ∈ J ∧ hasRole K Q A F t ρ) ∨
            (ρ.1 ∈ inactiveSet K Q A t ∧ SlotEligible K Q A t J ρ ∧ stepBack ρ = none) := by
          intro n
          induction n with
          | zero =>
            intro ρ h0
            change some (RA.extRole e) = some ρ at h0
            have hρEq : ρ = RA.extRole e := (Option.some.inj h0).symm
            subst hρEq
            by_cases hI : (RA.extRole e).1 ∈ inactiveSet K Q A t
            · right
              have hnone : stepBack (RA.extRole e) = none := by
                by_contra hne
                have hc : hasChargedAt (RA.extRole e) := by
                  by_contra hc'; simp [stepBack, hc'] at hne
                rcases hc with ⟨e', _, _, h2v', hm'⟩
                cases hd' : (RA.extRole e).2
                · simp [hd'] at hm'
                  have hW : (RA.extRole e).1 ∈ W := hm'.symm ▸ h2v'.1.1
                  simp only [W, activeSet, Finset.mem_sdiff] at hW; exact hW.2 hI
                · simp [hd'] at hm'
                  have hW : (RA.extRole e).1 ∈ W := hm'.symm ▸ h2v'.1.2.1
                  simp only [W, activeSet, Finset.mem_sdiff] at hW; exact hW.2 hI
              refine ⟨hI, ⟨hI, ?_⟩, hnone⟩
              cases hd' : (RA.extRole e).2
              · simp only [hd', Bool.false_eq_true, ite_false] at hext ⊢
                have hbJ : e.2.2 ∈ J := (hUnpaid_closed J hJU e.2.1 heJ e.2.2).1
                  (htEq ▸ (hS_sel e heS).2.1)
                exact ⟨e.2.2, hbJ, hext.2.2.2.2.2.1, hext.2.2.2.2.2.2.1⟩
              · simp only [hd', ite_true] at hext ⊢
                have haW : e.2.1 ∈ W := (htEq ▸ (hS_sel e heS).2.1).2.1
                have hus : usedOrSuppStart t (RA.extRole e).1 e.2.1 :=
                  Or.inl ⟨e, heS, htEq, hnc, Prod.ext rfl hd', rfl⟩
                have hinQ : t + (RA.extRole e).1 ∈ interior K + (Q : Set (Pt d)) := by
                  by_contra hnotQ
                  exact (Finset.mem_filter.mp hJU).2
                    (Or.inr (Or.inr ⟨(RA.extRole e).1,
                      Finset.mem_filter.mpr ⟨hI, hnotQ, e.2.1, haW, hus⟩, e.2.1, heJ, hus⟩))
                have hinfo := RA.inactive_start_extra t ht (RA.extRole e).1 hI e.2.1 haW hus
                rcases hinfo.2.2.2 hinQ with ⟨q, hqQ, htq, haq⟩
                exact ⟨q, hqQ, htq, e.2.1, heJ, hinfo.1, hinfo.2.1, haq⟩
            · left
              have hW : (RA.extRole e).1 ∈ W := by
                simp only [W, activeSet, Finset.mem_sdiff]; exact ⟨hext.1, hI⟩
              rcases Finset.mem_image.mp (Finset.mem_filter.mp hJU).1 with ⟨c, _, rfl⟩
              have haW := (Finset.mem_filter.mp heJ).1
              have hac := (Finset.mem_filter.mp heJ).2.choose_spec
              have hcomp : Ht.connectedComponentMk ⟨(RA.extRole e).1, hW⟩ = c := by
                cases hd' : (RA.extRole e).2
                · simp only [hd', Bool.false_eq_true, ite_false] at hext
                  have hbJ := (hUnpaid_closed _ hJU e.2.1 heJ e.2.2).1 (htEq ▸ (hS_sel e heS).2.1)
                  have hbW := (Finset.mem_filter.mp hbJ).1
                  have hbc := (Finset.mem_filter.mp hbJ).2.choose_spec
                  have hadj : Ht.Adj ⟨(RA.extRole e).1, hW⟩ ⟨e.2.2, hbW⟩ :=
                    ⟨hext.2.2.2.2.2.1, hext.2.2.2.2.2.2.1⟩
                  exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).trans hbc
                · simp only [hd', ite_true] at hext
                  have hadj : Ht.Adj ⟨e.2.1, haW⟩ ⟨(RA.extRole e).1, hW⟩ :=
                    ⟨hext.2.2.2.2.2.1, hext.2.2.2.2.2.2.1⟩
                  exact (SimpleGraph.ConnectedComponent.sound hadj.symm.reachable).trans hac
              exact ⟨Finset.mem_filter.mpr ⟨hW, hW, hcomp⟩, hext.2.2.2.1⟩
          | succ n ih =>
            intro ρ hsucc
            cases hprev : iterStep n (RA.extRole e) with
            | none => simp [iterStep, hprev] at hsucc
            | some ρ0 =>
              simp only [iterStep, hprev, Option.bind_some] at hsucc
              rcases ih ρ0 hprev with ⟨hρ0J, _⟩ | ⟨_, _, hnone⟩
              · have hc : hasChargedAt ρ0 := by by_contra hc'; simp [stepBack, hc'] at hsucc
                simp only [stepBack, dif_pos hc, Option.some.injEq] at hsucc
                have hs := Classical.choose_spec (hstep_ex ρ0 hc)
                rw [hsucc] at hs
                rcases hs with ⟨hdir, e', he'S, hts', h2v', hbody⟩
                by_cases hI : ρ.1 ∈ inactiveSet K Q A t
                · right
                  have hnone : stepBack ρ = none := by
                    by_contra hne
                    have hc' : hasChargedAt ρ := by by_contra hc''; simp [stepBack, hc''] at hne
                    rcases hc' with ⟨e'', _, _, h2v'', hm''⟩
                    cases hd' : ρ.2
                    · simp [hd'] at hm''
                      have hW : ρ.1 ∈ W := hm''.symm ▸ h2v''.1.1
                      simp only [W, activeSet, Finset.mem_sdiff] at hW; exact hW.2 hI
                    · simp [hd'] at hm''
                      have hW : ρ.1 ∈ W := hm''.symm ▸ h2v''.1.2.1
                      simp only [W, activeSet, Finset.mem_sdiff] at hW; exact hW.2 hI
                  refine ⟨hI, ⟨hI, ?_⟩, hnone⟩
                  cases hd' : ρ0.2
                  · simp only [hd', Bool.false_eq_true, ite_false] at hbody
                    have hρd : ρ.2 = false := hdir.trans hd'
                    simp only [hρd, Bool.false_eq_true, ite_false]
                    exact ⟨e'.2.1, hbody.1 ▸ hρ0J, hbody.2.2.2.2.1, hbody.2.2.2.2.2⟩
                  · simp only [hd', ite_true] at hbody
                    have hρd : ρ.2 = true := hdir.trans hd'
                    simp only [hρd, ite_true]
                    have hpW : e'.2.2 ∈ W := h2v'.1.2.1
                    have hus : usedOrSuppStart t ρ.1 e'.2.2 :=
                      Or.inr ⟨e', he'S, hts', h2v', hbody.2.2.1, hbody.2.1, rfl⟩
                    have hinQ : t + ρ.1 ∈ interior K + (Q : Set (Pt d)) := by
                      by_contra hnotQ
                      exact (Finset.mem_filter.mp hJU).2
                        (Or.inr (Or.inr ⟨ρ.1, Finset.mem_filter.mpr ⟨hI, hnotQ, e'.2.2, hpW, hus⟩,
                          e'.2.2, hbody.1 ▸ hρ0J, hus⟩))
                    have hinfo := RA.inactive_start_extra t ht ρ.1 hI e'.2.2 hpW hus
                    rcases hinfo.2.2.2 hinQ with ⟨q, hqQ, htq, hpq⟩
                    exact ⟨q, hqQ, htq, e'.2.2, hbody.1 ▸ hρ0J, hinfo.1, hinfo.2.1, hpq⟩
                · left
                  cases hd' : ρ0.2
                  · simp only [hd', Bool.false_eq_true, ite_false] at hbody
                    have hW : ρ.1 ∈ W := by
                      simp only [W, activeSet, Finset.mem_sdiff]; exact ⟨hbody.2.2.2.1.1, hI⟩
                    rcases Finset.mem_image.mp (Finset.mem_filter.mp hJU).1 with ⟨c, _, rfl⟩
                    have hpW := (Finset.mem_filter.mp hρ0J).1
                    have hpc := (Finset.mem_filter.mp hρ0J).2.choose_spec
                    have hadj : Ht.Adj ⟨ρ.1, hW⟩ ⟨ρ0.1, hpW⟩ := by
                      have ha1 := hbody.2.2.2.2.1
                      have ha2 := hbody.2.2.2.2.2
                      rw [← hbody.1] at ha1 ha2
                      exact ⟨ha1, ha2⟩
                    exact ⟨Finset.mem_filter.mpr ⟨hW, hW,
                      (SimpleGraph.ConnectedComponent.sound hadj.reachable).trans hpc⟩, hbody.2.2.2.1⟩
                  · simp only [hd', ite_true] at hbody
                    have hW : ρ.1 ∈ W := by
                      simp only [W, activeSet, Finset.mem_sdiff]; exact ⟨hbody.2.2.2.1.1, hI⟩
                    rcases Finset.mem_image.mp (Finset.mem_filter.mp hJU).1 with ⟨c, _, rfl⟩
                    have hpW := (Finset.mem_filter.mp hρ0J).1
                    have hpc := (Finset.mem_filter.mp hρ0J).2.choose_spec
                    have hadj : Ht.Adj ⟨ρ0.1, hpW⟩ ⟨ρ.1, hW⟩ := by
                      have ha1 := hbody.2.2.2.2.1
                      have ha2 := hbody.2.2.2.2.2
                      rw [← hbody.1] at ha1 ha2
                      exact ⟨ha1, ha2⟩
                    exact ⟨Finset.mem_filter.mpr ⟨hW, hW,
                      (SimpleGraph.ConnectedComponent.sound hadj.symm.reachable).trans hpc⟩, hbody.2.2.2.1⟩
              · rw [hnone] at hsucc; cases hsucc
        -- Prove termination within `2 * A.card + 1` steps (pigeonhole + `hstep_inj` + `hstep_ne_ext`):
        have hterm : ∃ n ≤ 2 * A.card + 1, ∃ ρ_end,
            iterStep n (RA.extRole e) = some ρ_end ∧ stepBack ρ_end = none := by
          by_contra hno
          push Not at hno
          have hsome : ∀ n ≤ 2 * A.card + 1, ∃ ρ, iterStep n (RA.extRole e) = some ρ := by
            intro n hn
            induction n with
            | zero => exact ⟨RA.extRole e, rfl⟩
            | succ n ih =>
              rcases ih (by omega) with ⟨ρ, hρ⟩
              have hne : stepBack ρ ≠ none := hno n (by omega) ρ hρ
              cases hsb : stepBack ρ with
              | none => exact (hne hsb).elim
              | some ρ' => exact ⟨ρ', by simp [iterStep, hρ, hsb]⟩
          let g : ℕ → Role d := fun n =>
            if hn : n ≤ 2 * A.card + 1 then Classical.choose (hsome n hn) else (0, false)
          have hg_spec : ∀ n (hn : n ≤ 2 * A.card + 1), iterStep n (RA.extRole e) = some (g n) :=
            fun n hn => by simpa [g, hn] using Classical.choose_spec (hsome n hn)
          have hg_mem : ∀ n ≤ 2 * A.card + 1, g n ∈ A ×ˢ ({false, true} : Finset Bool) := by
            intro n hn
            rcases hstep_prop n (g n) (hg_spec n hn) with ⟨_, hr⟩ | ⟨hI, _, _⟩
            · refine Finset.mem_product.mpr ⟨hr.1, ?_⟩; cases (g n).2 <;> simp
            · refine Finset.mem_product.mpr ⟨?_, ?_⟩
              · simp only [inactiveSet, Finset.mem_filter] at hI; exact hI.1
              · cases (g n).2 <;> simp
          have hg_inj : Set.InjOn g (Finset.range (2 * A.card + 2)) := by
            have haux : ∀ i j : ℕ, i < 2 * A.card + 2 → j < 2 * A.card + 2 → i < j → g i ≠ g j := by
              intro i j hi hj hlt hEq
              have hdesc : ∀ r ≤ i, g (j - r) = g (i - r) := by
                intro r hr
                induction r with
                | zero => simpa using hEq.symm
                | succ r ih =>
                  have h1 := hg_spec (j - r) (by omega)
                  have h2 := hg_spec (i - r) (by omega)
                  have hj1 : j - r = (j - (r + 1)) + 1 := by omega
                  have hi1 : i - r = (i - (r + 1)) + 1 := by omega
                  rw [hj1] at h1; rw [hi1] at h2
                  simp only [iterStep, hg_spec (j - (r + 1)) (by omega), Option.bind_some] at h1
                  simp only [iterStep, hg_spec (i - (r + 1)) (by omega), Option.bind_some] at h2
                  rw [← hj1, ih (by omega), hi1] at h1
                  exact hstep_inj _ _ _ h1 h2
              have h0 : g (j - i) = g 0 := by simpa using hdesc i le_rfl
              have hg0 : g 0 = RA.extRole e := Option.some.inj (hg_spec 0 (by omega)).symm
              have hlast := hg_spec (j - i) (by omega)
              have hji : j - i = (j - i - 1) + 1 := by omega
              rw [hji] at hlast
              simp only [iterStep, hg_spec (j - i - 1) (by omega), Option.bind_some] at hlast
              rw [← hji, h0, hg0] at hlast
              exact hstep_ne_ext _ e heS htEq hnc hlast
            intro i hi j hj hEq
            rw [Finset.mem_coe, Finset.mem_range] at hi hj
            rcases lt_trichotomy i j with hlt | heq | hgt
            · exact (haux i j hi hj hlt hEq).elim
            · exact heq
            · exact (haux j i hj hi hgt hEq.symm).elim
          have hcard := Finset.card_image_of_injOn hg_inj
          have hsub : (Finset.range (2 * A.card + 2)).image g ⊆ A ×ˢ ({false, true} : Finset Bool) := by
            intro ρ hρ
            rcases Finset.mem_image.mp hρ with ⟨n, hn, rfl⟩
            exact hg_mem n (by rw [Finset.mem_range] at hn; omega)
          have hle := Finset.card_le_card hsub
          rw [hcard, Finset.card_range, Finset.card_product, Finset.card_pair (by decide)] at hle
          omega
        rcases hterm with ⟨n, _, ρ_end, hiter, hnone⟩
        rcases hstep_prop n ρ_end hiter with ⟨hJ, hr⟩ | ⟨_, helig, _⟩
        · exfalso
          have hc := hUnpaid_hasCharged J hJU ρ_end hJ hr
          simp [stepBack, hc] at hnone
        · exact ⟨n, ρ_end, hiter, hnone, helig⟩
      -- Global injectivity of `e ↦ ρ_end`:
      have hexit_inj : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁.1 = t → e₂.1 = t →
          ¬ isCharging e₁ → ¬ isCharging e₂ →
          ∀ n₁ n₂ ρ_end,
            iterStep n₁ (RA.extRole e₁) = some ρ_end →
            iterStep n₂ (RA.extRole e₂) = some ρ_end →
            e₁ = e₂ := by
        intro e₁ he₁ e₂ he₂ ht₁ ht₂ hnc₁ hnc₂ n₁ n₂ ρ_end h1 h2
        wlog hle : n₁ ≤ n₂ generalizing e₁ e₂ n₁ n₂
        · exact (this e₂ he₂ e₁ he₁ ht₂ ht₁ hnc₂ hnc₁ n₂ n₁ h2 h1 (by omega)).symm
        -- Induct on `n₁` stepping backwards simultaneously from `ρ_end`:
        have hback : ∀ r ≤ n₁, iterStep (n₁ - r) (RA.extRole e₁) = iterStep (n₂ - r) (RA.extRole e₂) := by
          intro r hr
          induction r with
          | zero => simpa using h1.trans h2.symm
          | succ r ih =>
            have hEq := ih (by omega)
            have h1s : n₁ - r = (n₁ - (r + 1)) + 1 := by omega
            have h2s : n₂ - r = (n₂ - (r + 1)) + 1 := by omega
            rw [h1s, h2s] at hEq
            cases ha : iterStep (n₁ - (r + 1)) (RA.extRole e₁) with
            | none =>
              have : iterStep n₁ (RA.extRole e₁) = none := by
                have hmon : ∀ m k ρ, iterStep m ρ = none → iterStep (m + k) ρ = none := by
                  intro m k ρ hm; induction k with
                  | zero => exact hm
                  | succ k ik => simp [iterStep, ← Nat.add_assoc, ik]
                have := hmon (n₁ - (r + 1)) (r + 1) (RA.extRole e₁) ha
                rwa [Nat.sub_add_cancel (by omega)] at this
              rw [this] at h1; cases h1
            | some ρa =>
              cases hb : iterStep (n₂ - (r + 1)) (RA.extRole e₂) with
              | none =>
                have : iterStep n₂ (RA.extRole e₂) = none := by
                  have hmon : ∀ m k ρ, iterStep m ρ = none → iterStep (m + k) ρ = none := by
                    intro m k ρ hm; induction k with
                    | zero => exact hm
                    | succ k ik => simp [iterStep, ← Nat.add_assoc, ik]
                  have := hmon (n₂ - (r + 1)) (r + 1) (RA.extRole e₂) hb
                  rwa [Nat.sub_add_cancel (by omega)] at this
                rw [this] at h2; cases h2
              | some ρb =>
                simp only [iterStep, ha, hb, Option.bind_some] at hEq
                cases hs : stepBack ρa with
                | none =>
                  have : iterStep (n₁ - r) (RA.extRole e₁) = none := by
                    rw [h1s]; simp [iterStep, ha, hs]
                  have hmon : ∀ m k ρ, iterStep m ρ = none → iterStep (m + k) ρ = none := by
                    intro m k ρ hm; induction k with
                    | zero => exact hm
                    | succ k ik => simp [iterStep, ← Nat.add_assoc, ik]
                  have hnone1 := hmon (n₁ - r) r (RA.extRole e₁) this
                  rw [Nat.sub_add_cancel (by omega)] at hnone1
                  rw [hnone1] at h1; cases h1
                | some ρc =>
                  rw [hs] at hEq
                  exact congrArg some (hstep_inj ρa ρb ρc hs hEq.symm)
        have h0 := hback n₁ le_rfl
        rw [Nat.sub_self] at h0
        change some (RA.extRole e₁) = iterStep (n₂ - n₁) (RA.extRole e₂) at h0
        cases hdiff : n₂ - n₁ with
        | zero =>
          rw [hdiff] at h0
          change some (RA.extRole e₁) = some (RA.extRole e₂) at h0
          exact RA.ext_inj e₁ he₁ e₂ he₂ (ht₁.trans ht₂.symm) hnc₁ hnc₂ (Option.some.inj h0)
        | succ m =>
          exfalso
          rw [hdiff] at h0
          cases hm : iterStep m (RA.extRole e₂) with
          | none => simp [iterStep, hm] at h0
          | some ρm =>
            simp only [iterStep, hm, Option.bind_some] at h0
            exact hstep_ne_ext ρm e₁ he₁ ht₁ hnc₁ h0.symm
      -- Now for each `J ∈ Unpaid`, construct its odd cycle `O_J` and slice `assign J` to `oddGirth H[J]`:
      have hUnpaid_assign : ∀ J ∈ Unpaid,
          ∃ (sJ : Finset (Role d)),
            oddGirth (unblockedGraph K Q J) < ⊤ ∧
            (sJ.card : ℕ∞) = oddGirth (unblockedGraph K Q J) ∧
            (∀ ρ ∈ sJ, SlotEligible K Q A t J ρ ∧
              ∃ e ∈ S, e.1 = t ∧ e.2.1 ∈ J ∧ ¬ isCharging e ∧ ∃ n, iterStep n (RA.extRole e) = some ρ) := by
        intro J hJU
        have hJodd : Odd J.card := by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hJU).1 with ⟨c, hc, rfl⟩
          rw [hcomp_card c]; exact (Finset.mem_filter.mp hc).2
        obtain ⟨k, f, hk_odd, hk_ge3, hfinj, hfJ, hfarr⟩ :=
          exists_oddCycle_in_odd_component hJodd (hUnpaid_closed J hJU)
            (hdig.2.2.2.1 t ht) (hdig.2.2.2.2.1 t ht)
            (fun u hu hno => by
              obtain ⟨w, hwJ, h2v, _⟩ := hUnpaid_starts J hJU u hu hno
              exact ⟨w, hwJ, h2v⟩)
        let fJ : Fin k → J := fun r => ⟨f r, hfJ r⟩
        have hcycJ : IsOddCycleMap (unblockedGraph K Q J) k fJ :=
          ⟨hk_odd, hk_ge3, fun r₁ r₂ h => hfinj (congrArg Subtype.val h),
           fun r => hdig.2.2.2.2.2 t ht (f r) (f (finSucc r)) (hfarr r)⟩
        have hgirth_le : oddGirth (unblockedGraph K Q J) ≤ (k : ℕ∞) :=
          sInf_le ⟨k, fJ, rfl, hcycJ⟩
        have hgirth_lt : oddGirth (unblockedGraph K Q J) < ⊤ :=
          lt_of_le_of_lt hgirth_le (WithTop.coe_lt_top k)
        obtain ⟨g, _, _, hg_eq⟩ := oddGirth_attained_of_lt_top (unblockedGraph K Q J) hgirth_lt
        have hg_le_k : g ≤ k := by
          have : (g : ℕ∞) ≤ (k : ℕ∞) := hg_eq.symm ▸ hgirth_le
          exact_mod_cast this
        -- Map each `r : Fin k` to its exit role `exitOf r`:
        have he_mem : ∀ r : Fin k, (t, f r, f (finSucc r)) ∈ S := fun r => by
          have hJA : J ⊆ A := fun x hx => by
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hJU).1 with ⟨c, _, rfl⟩
            have hxW := (Finset.mem_filter.mp hx).1
            simp only [W, activeSet, Finset.mem_sdiff] at hxW; exact hxW.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht, Finset.mem_product.mpr ⟨hJA (hfJ r), hJA (hfJ (finSucc r))⟩⟩,
            ⟨k, f, hk_odd, hk_ge3, hfinj, hfarr, r, rfl, rfl⟩⟩
        let exitOf : Fin k → Role d := fun r =>
          Classical.choose (Classical.choose_spec (hexit_of_ext J hJU _ (he_mem r) rfl (hfJ r)))
        have hexit_spec : ∀ r : Fin k,
            (∃ n, iterStep n (RA.extRole (t, f r, f (finSucc r))) = some (exitOf r)) ∧
            SlotEligible K Q A t J (exitOf r) := fun r => by
          have hsp := Classical.choose_spec (Classical.choose_spec (hexit_of_ext J hJU _ (he_mem r) rfl (hfJ r)))
          exact ⟨⟨_, hsp.1⟩, hsp.2.2⟩
        have hexit_inj_r : Function.Injective exitOf := by
          intro r₁ r₂ hEq
          have hnc1 : ¬ isCharging (t, f r₁, f (finSucc r₁)) := fun hch =>
            (Finset.mem_filter.mp hJU).2 (Or.inr (Or.inl ⟨_, Finset.mem_filter.mpr ⟨he_mem r₁, rfl, hch⟩, hfJ r₁⟩))
          have hnc2 : ¬ isCharging (t, f r₂, f (finSucc r₂)) := fun hch =>
            (Finset.mem_filter.mp hJU).2 (Or.inr (Or.inl ⟨_, Finset.mem_filter.mpr ⟨he_mem r₂, rfl, hch⟩, hfJ r₂⟩))
          rcases (hexit_spec r₁).1 with ⟨n₁, hn₁⟩
          rcases (hexit_spec r₂).1 with ⟨n₂, hn₂⟩
          have heEq := hexit_inj _ (he_mem r₁) _ (he_mem r₂) rfl rfl hnc1 hnc2 n₁ n₂ (exitOf r₁)
            hn₁ (hEq.symm ▸ hn₂)
          exact hfinj (congrArg (fun e => e.2.1) heEq)
        have hfull_card : (Finset.univ.image exitOf).card = k := by
          rw [Finset.card_image_of_injective _ hexit_inj_r, Finset.card_univ, Fintype.card_fin]
        obtain ⟨sJ, hsJsub, hsJcard⟩ := Finset.exists_subset_card_eq (hfull_card.symm ▸ hg_le_k)
        refine ⟨sJ, hgirth_lt, by rw [hsJcard, hg_eq], fun ρ hρ => ?_⟩
        rcases Finset.mem_image.mp (hsJsub hρ) with ⟨r, _, rfl⟩
        have hnc : ¬ isCharging (t, f r, f (finSucc r)) := fun hch =>
          (Finset.mem_filter.mp hJU).2 (Or.inr (Or.inl ⟨_, Finset.mem_filter.mpr ⟨he_mem r, rfl, hch⟩, hfJ r⟩))
        exact ⟨(hexit_spec r).2, (t, f r, f (finSucc r)), he_mem r, rfl, hfJ r, hnc, (hexit_spec r).1⟩
      let assign : Finset (Pt d) → Finset (Role d) := fun J =>
        if h : J ∈ Unpaid then Classical.choose (hUnpaid_assign J h) else ∅
      have hvalid : ValidSlotAssignment K Q A t Unpaid assign := by
        refine ⟨fun J hJU => ?_, fun J₁ h1 J₂ h2 hne => ?_⟩
        · have hsp := Classical.choose_spec (hUnpaid_assign J hJU)
          have hJO := (Finset.mem_filter.mp hJU).1
          rcases Finset.mem_image.mp hJO with ⟨c, hc, rfl⟩
          refine ⟨hcomp_mem c, hcomp_card c ▸ (Finset.mem_filter.mp hc).2, hsp.1, ?_, ?_⟩
          · simpa only [assign, dif_pos hJU] using hsp.2.1
          · intro ρ hρ
            simp only [assign, dif_pos hJU] at hρ
            exact (hsp.2.2 ρ hρ).1
        · rw [Finset.disjoint_left]
          intro ρ hρ1 hρ2
          simp only [assign, dif_pos h1] at hρ1
          simp only [assign, dif_pos h2] at hρ2
          rcases (Classical.choose_spec (hUnpaid_assign J₁ h1)).2.2 ρ hρ1 with
            ⟨_, e₁, he₁, ht₁, he₁J, hnc₁, n₁, hn₁⟩
          rcases (Classical.choose_spec (hUnpaid_assign J₂ h2)).2.2 ρ hρ2 with
            ⟨_, e₂, he₂, ht₂, he₂J, hnc₂, n₂, hn₂⟩
          have heEq := hexit_inj e₁ he₁ e₂ he₂ ht₁ ht₂ hnc₁ hnc₂ n₁ n₂ ρ hn₁ hn₂
          exact Finset.disjoint_left.mp
            (hdisj_O J₁ (Finset.mem_filter.mp h1).1 J₂ (Finset.mem_filter.mp h2).1 hne)
            he₁J (heEq ▸ he₂J)
      -- Bound `slotPenalty` above by `A.powerset.card` so `le_csSup` applies:
      have hbdd : BddAbove {k : ℕ | ∃ (comps : Finset (Finset (Pt d)))
          (a : Finset (Pt d) → Finset (Role d)), ValidSlotAssignment K Q A t comps a ∧ comps.card = k} := by
        refine ⟨A.powerset.card, ?_⟩
        rintro m ⟨comps, a, ⟨hv, _⟩, rfl⟩
        refine Finset.card_le_card fun J hJ => ?_
        rcases (hv J hJ).1 with ⟨c, hc⟩
        refine Finset.mem_powerset.mpr fun x hx => ?_
        have hxW := ((hc x).mp hx).1
        simp only [activeSet, Finset.mem_sdiff] at hxW; exact hxW.1
      exact le_csSup hbdd ⟨Unpaid, assign, hvalid, rfl⟩
    change oddComponentsCount Ht ≤ _
    omega
  -- Combine `hOut_ge`, `hpath_split`, `hcharge_sum`, and `hper_t`!
  have hsum_per : ∑ t ∈ F, ((activeSet K Q A t).card + oddComponentsCount (unblockedGraph K Q (activeSet K Q A t))) ≤
      ∑ t ∈ F, slotPenalty K Q A t + 2 * OutAll.card := by
    have h1 : ∑ t ∈ F, oddComponentsCount (unblockedGraph K Q (activeSet K Q A t)) ≤
        ∑ t ∈ F, (slotPenalty K Q A t + (UnchargedAt t).card + (TransFrom t).card + (ExtraAt t).card) :=
      Finset.sum_le_sum hper_t
    have h2 : ∑ t ∈ F, numDirectedPaths K Q A F t =
        ∑ t ∈ F, (UnchargedAt t).card + ∑ t ∈ F, (TransFrom t).card := by
      rw [Finset.sum_congr rfl hpath_split, Finset.sum_add_distrib, hcharge_sum]
    simp only [Finset.sum_add_distrib] at h1 hOut_ge ⊢
    have hExtra_le : ∑ t ∈ F, (ExtraAt t).card ≤ ∑ t ∈ F, 2 * (ExtraAt t).card :=
      Finset.sum_le_sum fun t _ => by omega
    omega
  have hsum_R : ∑ t ∈ F,
      (((activeSet K Q A t).card : ℝ) +
        (oddComponentsCount (unblockedGraph K Q (activeSet K Q A t)) : ℝ) -
        (slotPenalty K Q A t : ℝ)) ≤ 2 * (OutAll.card : ℝ) := by
    have hcast : ((∑ t ∈ F, ((activeSet K Q A t).card +
        oddComponentsCount (unblockedGraph K Q (activeSet K Q A t))) : ℕ) : ℝ) ≤
        ((∑ t ∈ F, slotPenalty K Q A t + 2 * OutAll.card : ℕ) : ℝ) := by exact_mod_cast hsum_per
    simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Finset.sum_add_distrib] at hcast
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    linarith
  calc
    ∑ t ∈ F, (((activeSet K Q A t).card +
        (oddComponentsCount (unblockedGraph K Q (activeSet K Q A t)) : ℝ) -
        (slotPenalty K Q A t : ℝ)) / 2)
      = (∑ t ∈ F, (((activeSet K Q A t).card : ℝ) +
          (oddComponentsCount (unblockedGraph K Q (activeSet K Q A t)) : ℝ) -
          (slotPenalty K Q A t : ℝ))) / 2 := (Finset.sum_div _ _ _).symm
    _ ≤ (2 * (OutAll.card : ℝ)) / 2 := div_le_div_of_nonneg_right hsum_R (by norm_num)
    _ = (OutAll.card : ℝ) := by ring

/-- **Theorem 1.2 (`\label{thm:integrated}`):** Integrated odd-component bound. -/
theorem theorem_1_2_proof (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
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
      ∀ t ∈ interior K, slotPenalty K Q A t = 0) := by
  have hA : (A : Set (Fin d → ℝ)) ⊆ frontier K := Set.Subset.trans (Finset.coe_subset.mpr hAC) hC
  have hDisjQA : Disjoint Q A := Disjoint.mono_right hAC hDisj
  obtain ⟨hmeas, hfin⟩ := integrated_integrand_measurable hd hK Q A
  obtain ⟨hint, hle⟩ := lemma_finite_reduction hd hK hQ hA hDisjQA μ hμ _ hmeas hfin
    (finite_integrated_bound hd hK hQ hC hDisj hTF hAC)
  obtain ⟨h1, h2, h3⟩ := slotPenalty_bounds hd hK hQ hC hDisj hTF hAC
  exact ⟨hint, hle, h1, h2, h3⟩

/-! ### Section 4: Proof of Corollary 1.3 (`corollary_1_3_proof`) -/

private lemma translateEnvelope_empty (μ : Measure (Pt d)) :
    translateEnvelope μ (∅ : Set (Pt d)) = 0 := by
  unfold translateEnvelope
  have h0 : sInf {r : ℝ≥0∞ | ∃ ν : Measure (Pt d),
      (∀ x ∈ (∅ : Set (Pt d)), translateMeasure μ x ≤ ν) ∧ ν Set.univ = r} = 0 := by
    apply le_antisymm
    · exact sInf_le ⟨0, fun _ hx => (Set.notMem_empty _ hx).elim, by simp⟩
    · exact bot_le
  rw [h0]; simp

private lemma translateEnvelope_mono (μ : Measure (Pt d)) [IsProbabilityMeasure μ]
    {X Y : Set (Pt d)} (hXY : X ⊆ Y) (hY : Y.Finite) :
    translateEnvelope μ X ≤ translateEnvelope μ Y := by
  unfold translateEnvelope
  apply ENNReal.toReal_mono
  · have hlt : sInf {r : ℝ≥0∞ | ∃ ν : Measure (Pt d),
        (∀ x ∈ Y, translateMeasure μ x ≤ ν) ∧ ν Set.univ = r} ≠ ⊤ := by
      have hsum_app : ∀ (s : Finset (Pt d)) (t : Set (Pt d)),
          (∑ x ∈ s, translateMeasure μ x) t = ∑ x ∈ s, translateMeasure μ x t := by
        intro s t
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Measure.add_apply, ih]
      let ν0 : Measure (Pt d) := ∑ x ∈ hY.toFinset, translateMeasure μ x
      have hle : sInf {r : ℝ≥0∞ | ∃ ν : Measure (Pt d),
          (∀ x ∈ Y, translateMeasure μ x ≤ ν) ∧ ν Set.univ = r} ≤ ν0 Set.univ := by
        refine sInf_le ⟨ν0, fun x hx => ?_, rfl⟩
        exact Measure.le_iff'.mpr fun s => by
          dsimp only [ν0]; rw [hsum_app]
          exact Finset.single_le_sum (f := fun y => translateMeasure μ y s)
            (fun _ _ => bot_le) (hY.mem_toFinset.mpr hx)
      have hfin : ν0 Set.univ ≠ ⊤ := by
        dsimp only [ν0]; rw [hsum_app]
        refine ENNReal.sum_ne_top.mpr fun x _ => ?_
        unfold translateMeasure
        have hmeas : Measurable (fun t : Pt d => t + x) := measurable_id.add_const x
        rw [Measure.map_apply hmeas MeasurableSet.univ]
        simp
      exact ne_top_of_le_ne_top hfin hle
    exact hlt
  · exact sInf_le_sInf fun r ⟨ν, hν, hr⟩ => ⟨ν, fun x hx => hν x (hXY hx), hr⟩

private lemma oddComponentsCount_iso {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (e : G ≃g H) : oddComponentsCount G = oddComponentsCount H := by
  unfold oddComponentsCount
  let f : G.ConnectedComponent → H.ConnectedComponent := fun c => c.map e.toHom
  let g : H.ConnectedComponent → G.ConnectedComponent := fun c => c.map e.symm.toHom
  have hfg : ∀ c, f (g c) = c := fun c => by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ v =>
      change H.connectedComponentMk (e (e.symm v)) = H.connectedComponentMk v
      simp
  have hgf : ∀ c, g (f c) = c := fun c => by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ v =>
      change G.connectedComponentMk (e.symm (e v)) = G.connectedComponentMk v
      simp
  have hcard_supp : ∀ c : G.ConnectedComponent, (f c).supp.ncard = c.supp.ncard := by
    intro c
    have himg : (f c).supp = e '' c.supp := by
      ext w
      constructor
      · intro hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        have h1 : f (G.connectedComponentMk (e.symm w)) = f c := by
          change H.connectedComponentMk (e (e.symm w)) = f c
          simpa using hw
        have h2 := congrArg g h1
        rw [hgf, hgf] at h2
        exact h2
      · rintro ⟨v, hv, rfl⟩
        change H.connectedComponentMk (e v) = f c
        have h1 : f (G.connectedComponentMk v) = f c := congrArg f hv
        exact h1
    rw [himg, Set.ncard_image_of_injective _ e.injective]
  have hset : {c : H.ConnectedComponent | Odd c.supp.ncard} =
      f '' {c : G.ConnectedComponent | Odd c.supp.ncard} := by
    ext c
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro hodd
      refine ⟨g c, ?_, hfg c⟩
      rw [← hcard_supp (g c), hfg c]
      exact hodd
    · rintro ⟨c0, hodd, rfl⟩
      rw [hcard_supp c0]; exact hodd
  rw [hset, Set.ncard_image_of_injective _ (Function.LeftInverse.injective hgf)]

private lemma oddComponentsCount_union_disj {V : Type} [Fintype V] (G : SimpleGraph V)
    {S T : Set V} (hdisj : Disjoint S T) (hno : ∀ s ∈ S, ∀ t ∈ T, ¬ G.Adj s t)
    (hPM_T : HasPerfectMatching (G.induce T)) :
    oddComponentsCount (G.induce (S ∪ T)) = oddComponentsCount (G.induce S) := by
  -- Every component of `G.induce (S ∪ T)` lies wholly in `S` or wholly in `T`; those in `T` are even!
  have hTeven : ∀ c : (G.induce T).ConnectedComponent, Even c.supp.ncard := by
    intro c
    rcases hPM_T with ⟨M, hM⟩
    let Vs : Finset {x : V // x ∈ T} := Finset.univ.filter (fun v => v ∈ c.supp)
    let Ms : Finset (Sym2 {x : V // x ∈ T}) := M.filter (fun e => ∃ v ∈ Vs, v ∈ e)
    have hcard_c : c.supp.ncard = Vs.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [Vs]
    have hbi : Vs = Ms.biUnion (fun e => Finset.univ.filter (fun v => v ∈ e)) := by
      ext v
      constructor
      · intro hv
        rcases hM.2 v with ⟨e, heM, hve⟩
        exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heM, v, hv, hve⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve⟩⟩
      · intro hv
        rcases Finset.mem_biUnion.mp hv with ⟨e, heMs, hve⟩
        rcases Finset.mem_filter.mp heMs with ⟨heM, u, huVs, hue⟩
        have hv_in : v ∈ e := (Finset.mem_filter.mp hve).2
        have hreach : (G.induce T).Reachable u v := by
          have hedge := hM.1.1 e heM
          induction e using Sym2.ind with
          | _ a b =>
            have hab : (G.induce T).Adj a b := hedge
            rcases Sym2.mem_iff.mp hue with rfl | rfl <;> rcases Sym2.mem_iff.mp hv_in with rfl | rfl
            · exact SimpleGraph.Reachable.refl _
            · exact hab.reachable
            · exact hab.symm.reachable
            · exact SimpleGraph.Reachable.refl _
        have hvc : (G.induce T).connectedComponentMk v = c :=
          (SimpleGraph.ConnectedComponent.sound hreach.symm).trans (Finset.mem_filter.mp huVs).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc⟩
    rw [hcard_c, hbi, Finset.card_biUnion]
    · have h2 : ∀ e ∈ Ms, (Finset.univ.filter (fun v : {x : V // x ∈ T} => v ∈ e)).card = 2 := by
        intro e he
        have hedge := hM.1.1 e (Finset.mem_filter.mp he).1
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := fun h => (G.induce T).loopless.irrefl a (h ▸ hedge)
          have hflt : Finset.univ.filter (fun v : {x : V // x ∈ T} => v ∈ s(a, b)) = {a, b} := by
            ext v; simp [Sym2.mem_iff]
          rw [hflt, Finset.card_pair hab]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
      exact ⟨Ms.card, by ring⟩
    · intro e₁ h1 e₂ h2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hM.1.2 e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1 hne v
        (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2
  -- Embedding of `S`-components into `(S ∪ T)`-components:
  let embS : G.induce S →g G.induce (S ∪ T) :=
    { toFun := fun v => ⟨v.1, Or.inl v.2⟩, map_rel' := fun h => h }
  let embT : G.induce T →g G.induce (S ∪ T) :=
    { toFun := fun v => ⟨v.1, Or.inr v.2⟩, map_rel' := fun h => h }
  have hembS_inj : Function.Injective embS := fun _ _ h =>
    Subtype.ext (congrArg (Subtype.val : {x : V // x ∈ S ∪ T} → V) h)
  have hembT_inj : Function.Injective embT := fun _ _ h =>
    Subtype.ext (congrArg (Subtype.val : {x : V // x ∈ S ∪ T} → V) h)
  have hwalk_S : ∀ {u v : {x : V // x ∈ S ∪ T}},
      (G.induce (S ∪ T)).Reachable u v → u.1 ∈ S → v.1 ∈ S := by
    intro u v hreach
    rcases hreach with ⟨p⟩
    induction p with
    | nil => exact id
    | @cons a b c hadj _ ih =>
      intro haS
      apply ih
      rcases b.2 with h | h
      · exact h
      · exact (hno a.1 haS b.1 h hadj).elim
  have hmap_S_supp : ∀ c : (G.induce S).ConnectedComponent,
      (c.map embS).supp = embS '' c.supp := by
    intro c
    ext w
    constructor
    · intro hw
      obtain ⟨u, hu⟩ := c.nonempty_supp
      have hreach : (G.induce (S ∪ T)).Reachable (embS u) w :=
        SimpleGraph.ConnectedComponent.exact ((congrArg (SimpleGraph.ConnectedComponent.map embS) hu).trans hw.symm)
      have hwS : w.1 ∈ S := hwalk_S hreach u.2
      refine ⟨⟨w.1, hwS⟩, ?_, Subtype.ext rfl⟩
      rcases hreach with ⟨p⟩
      have hreachS : (G.induce S).Reachable u ⟨w.1, hwS⟩ := by
        have hrec : ∀ {a b : {x : V // x ∈ S ∪ T}} (q : (G.induce (S ∪ T)).Walk a b)
            (ha : a.1 ∈ S) (hb : b.1 ∈ S), (G.induce S).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
          intro a b q
          induction q with
          | nil => intro _ _; exact SimpleGraph.Reachable.refl _
          | @cons a m b hadj q' ih =>
            intro ha hb
            have hmid : m.1 ∈ S := by
              rcases m.2 with h | h
              · exact h
              · exact (hno a.1 ha m.1 h hadj).elim
            exact (SimpleGraph.Adj.reachable (show (G.induce S).Adj ⟨a.1, ha⟩ ⟨m.1, hmid⟩ from hadj)).trans (ih hmid hb)
        exact hrec p u.2 hwS
      exact (SimpleGraph.ConnectedComponent.sound hreachS.symm).trans hu
    · rintro ⟨v, hv, rfl⟩
      exact congrArg (SimpleGraph.ConnectedComponent.map embS) hv
  have hmap_S_inj : Function.Injective (SimpleGraph.ConnectedComponent.map embS) := by
    intro c₁ c₂ hEq
    obtain ⟨u, hu⟩ := c₁.nonempty_supp
    have h1 : embS u ∈ (c₂.map embS).supp := by
      rw [← hEq]; exact congrArg (SimpleGraph.ConnectedComponent.map embS) hu
    rw [hmap_S_supp] at h1
    rcases h1 with ⟨v, hv, huv⟩
    have huv' : u = v := (hembS_inj huv).symm
    rw [← hu, huv', hv]
  have hmap_T_supp : ∀ c : (G.induce T).ConnectedComponent,
      (c.map embT).supp = embT '' c.supp := by
    intro c
    ext w
    constructor
    · intro hw
      obtain ⟨u, hu⟩ := c.nonempty_supp
      have hreach : (G.induce (S ∪ T)).Reachable (embT u) w :=
        SimpleGraph.ConnectedComponent.exact ((congrArg (SimpleGraph.ConnectedComponent.map embT) hu).trans hw.symm)
      have hwT : w.1 ∈ T := by
        rcases w.2 with hwS | hwT
        · exfalso
          exact Set.disjoint_left.mp hdisj (hwalk_S hreach.symm hwS) u.2
        · exact hwT
      refine ⟨⟨w.1, hwT⟩, ?_, Subtype.ext rfl⟩
      rcases hreach with ⟨p⟩
      have hreachT : (G.induce T).Reachable u ⟨w.1, hwT⟩ := by
        have hrec : ∀ {a b : {x : V // x ∈ S ∪ T}} (q : (G.induce (S ∪ T)).Walk a b)
            (ha : a.1 ∈ T) (hb : b.1 ∈ T), (G.induce T).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
          intro a b q
          induction q with
          | nil => intro _ _; exact SimpleGraph.Reachable.refl _
          | @cons a m b hadj q' ih =>
            intro ha hb
            have hmid : m.1 ∈ T := by
              rcases m.2 with h | h
              · exact (hno m.1 h a.1 ha hadj.symm).elim
              · exact h
            exact (SimpleGraph.Adj.reachable (show (G.induce T).Adj ⟨a.1, ha⟩ ⟨m.1, hmid⟩ from hadj)).trans (ih hmid hb)
        exact hrec p u.2 hwT
      exact (SimpleGraph.ConnectedComponent.sound hreachT.symm).trans hu
    · rintro ⟨v, hv, rfl⟩
      exact congrArg (SimpleGraph.ConnectedComponent.map embT) hv
  have hset : {c : (G.induce (S ∪ T)).ConnectedComponent | Odd c.supp.ncard} =
      (SimpleGraph.ConnectedComponent.map embS) '' {c : (G.induce S).ConnectedComponent | Odd c.supp.ncard} := by
    ext c
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro hodd
      obtain ⟨w, hw⟩ := c.nonempty_supp
      rcases w.2 with hwS | hwT
      · let cS := (G.induce S).connectedComponentMk ⟨w.1, hwS⟩
        have hcEq : cS.map embS = c := hw
        refine ⟨cS, ?_, hcEq⟩
        rw [← hcEq, hmap_S_supp, Set.ncard_image_of_injective _ hembS_inj] at hodd
        exact hodd
      · exfalso
        let cT := (G.induce T).connectedComponentMk ⟨w.1, hwT⟩
        have hcEq : cT.map embT = c := hw
        rw [← hcEq, hmap_T_supp, Set.ncard_image_of_injective _ hembT_inj] at hodd
        exact Nat.not_even_iff_odd.mpr hodd (hTeven cT)
    · rintro ⟨cS, hodd, rfl⟩
      rw [hmap_S_supp, Set.ncard_image_of_injective _ hembS_inj]
      exact hodd
  unfold oddComponentsCount
  rw [hset, Set.ncard_image_of_injective _ hmap_S_inj]

/-- Weak part of Corollary 1.3 factored out so it can be applied to any `C' ⊆ C` as well. -/
private theorem corollary_1_3_weak (hd : 1 ≤ d) {K : Set (Pt d)}
    (hK : IsConvexBody K) {C : Finset (Pt d)}
    (hC : (C : Set (Pt d)) ⊆ frontier K)
    (hTF : IsTriangleFree (compatGraph K C))
    (μ : Measure (Pt d)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1) :
    (minLights K (C : Set (Pt d)) : ℝ) ≤ translateEnvelope μ (C : Set (Pt d)) := by
  obtain ⟨S, hStb⟩ := (tutte_berge (compatGraph K C)).2
  let A : Finset (Pt d) := C.filter (fun x => ∃ hx : x ∈ C, (⟨x, hx⟩ : C) ∉ S)
  have hAC : A ⊆ C := Finset.filter_subset _ _
  have hAS_card : A.card + S.card = C.card := by
    have h1 : A.card = (Finset.univ.filter (fun v : C => v ∉ S)).card := by
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.choose_spec⟩
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro v hv; exact ⟨v.1, Finset.mem_filter.mpr ⟨v.2, v.2, (Finset.mem_filter.mp hv).2⟩, rfl⟩
    rw [h1]
    have h2 : (Finset.univ.filter (fun v : C => v ∉ S)).card + (Finset.univ.filter (fun v : C => v ∈ S)).card =
        (Finset.univ : Finset C).card := by
      rw [add_comm]; exact Finset.card_filter_add_card_filter_not (fun v : C => v ∈ S)
    have h3 : (Finset.univ.filter (fun v : C => v ∈ S)) = S := by ext v; simp
    rw [h3, Finset.card_univ, Fintype.card_coe] at h2
    exact h2
  have hiso : unblockedGraph K ∅ A ≃g (compatGraph K C).induce {v : C | v ∉ S} :=
    { toFun := fun v => ⟨⟨v.1, hAC v.2⟩, (Finset.mem_filter.mp v.2).2.choose_spec⟩
      invFun := fun v => ⟨v.1.1, Finset.mem_filter.mpr ⟨v.1.2, v.1.2, v.2⟩⟩
      left_inv := fun v => Subtype.ext rfl
      right_inv := fun v => Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := fun {a b} => by simp [unblockedGraph, compatGraph] }
  have hodd_eq : oddComponentsCount (unblockedGraph K ∅ A) =
      oddComponentsCount ((compatGraph K C).induce {v : C | v ∉ S}) :=
    oddComponentsCount_iso _ _ hiso
  have hT12 := theorem_1_2_proof hd hK (Q := ∅) (by simp) hC (by simp) hTF hAC μ hμ
  dsimp only at hT12
  have hψ_const : ∀ t ∈ interior K,
      (((activeSet K ∅ A t).card +
        (oddComponentsCount (unblockedGraph K ∅ (activeSet K ∅ A t)) : ℝ) -
        (slotPenalty K ∅ A t : ℝ)) / 2) =
      (((A.card : ℝ) + (oddComponentsCount (unblockedGraph K ∅ A) : ℝ)) / 2) := by
    intro t ht
    have hW : activeSet K ∅ A t = A := by ext x; simp [activeSet, inactiveSet]
    have hr : slotPenalty K ∅ A t = 0 := hT12.2.2.1 (by simp) t ht
    rw [hW, hr]; simp
  have hint_eq : (∫ t in interior K,
      (((activeSet K ∅ A t).card +
        (oddComponentsCount (unblockedGraph K ∅ (activeSet K ∅ A t)) : ℝ) -
        (slotPenalty K ∅ A t : ℝ)) / 2) ∂μ) =
      ((A.card : ℝ) + (oddComponentsCount (unblockedGraph K ∅ A) : ℝ)) / 2 := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_interior hψ_const,
      MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hμ, ENNReal.toReal_one, one_mul]
  have hle := hT12.2.1
  rw [hint_eq, Finset.empty_union, Finset.coe_empty, translateEnvelope_empty, sub_zero] at hle
  have hmono : translateEnvelope μ (A : Set (Pt d)) ≤ translateEnvelope μ (C : Set (Pt d)) :=
    translateEnvelope_mono μ (Finset.coe_subset.mpr hAC) C.finite_toSet
  have hm_eq : minLights K (C : Set (Pt d)) = C.card - maxMatchingSize (compatGraph K C) :=
    minLights_eq_card_sub_maxMatchingSize hd hK hC hTF
  have h2m : 2 * minLights K (C : Set (Pt d)) = A.card + oddComponentsCount (unblockedGraph K ∅ A) := by
    rw [hm_eq, hodd_eq]
    rw [Fintype.card_coe] at hStb
    have hle_c : maxMatchingSize (compatGraph K C) ≤ C.card := by omega
    omega
  have hmR : (minLights K (C : Set (Pt d)) : ℝ) =
      ((A.card : ℝ) + (oddComponentsCount (unblockedGraph K ∅ A) : ℝ)) / 2 := by
    have : (2 : ℝ) * (minLights K (C : Set (Pt d)) : ℝ) =
        (A.card : ℝ) + (oddComponentsCount (unblockedGraph K ∅ A) : ℝ) := by exact_mod_cast h2m
    linarith
  linarith

set_option maxHeartbeats 1600000 in
/-- **Corollary 1.3 (`\label{cor:trifree}`):** Triangle-free envelope comparison (weak and strict). -/
theorem corollary_1_3_proof (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C : Finset (Fin d → ℝ)}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hTF : IsTriangleFree (compatGraph K C))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1) :
    (minLights K (C : Set (Fin d → ℝ)) : ℝ) ≤ translateEnvelope μ (C : Set (Fin d → ℝ)) ∧
    (StrictnessHypotheses K C μ →
      (minLights K (C : Set (Fin d → ℝ)) : ℝ) < translateEnvelope μ (C : Set (Fin d → ℝ))) := by
  refine ⟨corollary_1_3_weak hd hK hC hTF μ hμ, ?_⟩
  intro ⟨hConv, ⟨i0, hi0C, j0, hj0C, hij0⟩, hSupp⟩
  have hGE := gallai_edmonds_structure (compatGraph K C)
  dsimp only at hGE
  have hmem_geA : ∀ x : Pt d, x ∈ geNeighborsFinset K C ↔
      x ∈ C ∧ ∃ hx : x ∈ C, (⟨x, hx⟩ : C) ∈ geNeighbors (compatGraph K C) := fun x => by
    simp only [geNeighborsFinset, Finset.mem_filter]
  -- Case 1: `geNeighborsFinset K C` is nonempty -> delete `A` and apply `lemma_finite_exposure`!
  by_cases hAne : (geNeighborsFinset K C).Nonempty
  · obtain ⟨a, haA⟩ := hAne
    have haC : a ∈ C := (hmem_geA a).mp haA |>.1
    let C' : Finset (Pt d) := C \ geNeighborsFinset K C
    have hC'sub : C' ⊆ C.erase a := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ haA), (Finset.mem_sdiff.mp hx).1⟩
    have hC'C : C' ⊆ C := Finset.sdiff_subset
    have ha_not_hull : a ∉ convexHull ℝ ((C.erase a : Finset (Pt d)) : Set (Pt d)) := by
      convert hConv a haC using 2
      ext x; simp [Finset.mem_erase]
    have hexp : translateEnvelope μ ((C.erase a : Finset (Pt d)) : Set (Pt d)) <
        translateEnvelope μ (C : Set (Pt d)) :=
      lemma_finite_exposure hd hK hC haC ha_not_hull μ hμ hSupp
    have hmono : translateEnvelope μ (C' : Set (Pt d)) ≤
        translateEnvelope μ ((C.erase a : Finset (Pt d)) : Set (Pt d)) :=
      translateEnvelope_mono μ (Finset.coe_subset.mpr hC'sub) (C.erase a).finite_toSet
    -- Show `m(C) ≤ translateEnvelope μ C'` via `theorem_1_2_proof` with `Q = ∅`, `A = C'`:
    have hT12 := theorem_1_2_proof hd hK (Q := ∅) (by simp) hC (by simp) hTF hC'C μ hμ
    dsimp only at hT12
    have hψ_const : ∀ t ∈ interior K,
        (((activeSet K ∅ C' t).card +
          (oddComponentsCount (unblockedGraph K ∅ (activeSet K ∅ C' t)) : ℝ) -
          (slotPenalty K ∅ C' t : ℝ)) / 2) =
        (((C'.card : ℝ) + (oddComponentsCount (unblockedGraph K ∅ C') : ℝ)) / 2) := by
      intro t ht
      have hW : activeSet K ∅ C' t = C' := by ext x; simp [activeSet, inactiveSet]
      have hr : slotPenalty K ∅ C' t = 0 := hT12.2.2.1 (by simp) t ht
      rw [hW, hr]; simp
    have hint_eq : (∫ t in interior K,
        (((activeSet K ∅ C' t).card +
          (oddComponentsCount (unblockedGraph K ∅ (activeSet K ∅ C' t)) : ℝ) -
          (slotPenalty K ∅ C' t : ℝ)) / 2) ∂μ) =
        ((C'.card : ℝ) + (oddComponentsCount (unblockedGraph K ∅ C') : ℝ)) / 2 := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_interior hψ_const,
        MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hμ, ENNReal.toReal_one, one_mul]
    have hle := hT12.2.1
    rw [hint_eq, Finset.empty_union, Finset.coe_empty, translateEnvelope_empty, sub_zero] at hle
    -- Compute `oddComponentsCount (unblockedGraph K ∅ C') = oddComponentsCount ((compatGraph K C).induce E)`:
    have hiso : unblockedGraph K ∅ C' ≃g
        (compatGraph K C).induce (geExposable (compatGraph K C) ∪ geRemainder (compatGraph K C)) :=
      { toFun := fun v => ⟨⟨v.1, hC'C v.2⟩, by
          have hvnotA : ⟨v.1, hC'C v.2⟩ ∉ geNeighbors (compatGraph K C) := fun h =>
            (Finset.mem_sdiff.mp v.2).2 ((hmem_geA v.1).mpr ⟨hC'C v.2, hC'C v.2, h⟩)
          rcases hGE.1 ⟨v.1, hC'C v.2⟩ with hE | hA | hR
          · exact Or.inl hE
          · exact (hvnotA hA).elim
          · exact Or.inr hR⟩
        invFun := fun v => ⟨v.1.1, Finset.mem_sdiff.mpr ⟨v.1.2, fun hA => by
          have hvA := ((hmem_geA v.1.1).mp hA).2.choose_spec
          rcases v.2 with hE | hR
          · exact Set.disjoint_left.mp hGE.2.1.1 hE hvA
          · exact Set.disjoint_left.mp hGE.2.1.2.2 hvA hR⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        map_rel_iff' := fun {a b} => by
          simp only [unblockedGraph, compatGraph, SimpleGraph.induce_adj]
          exact ⟨fun h => ⟨h, fun q hq => (Finset.notMem_empty q hq).elim⟩, fun h => h.1⟩ }
    have hodd_eq : oddComponentsCount (unblockedGraph K ∅ C') =
        oddComponentsCount ((compatGraph K C).induce (geExposable (compatGraph K C))) := by
      rw [oddComponentsCount_iso _ _ hiso]
      exact oddComponentsCount_union_disj (compatGraph K C) hGE.2.1.2.1 hGE.2.2.1 hGE.2.2.2.2.1
    have hAcard : (geNeighborsFinset K C).card = (geNeighbors (compatGraph K C)).ncard := by
      have h1 : (geNeighborsFinset K C).card =
          (Finset.univ.filter (fun v : C => v ∈ geNeighbors (compatGraph K C))).card := by
        refine Finset.card_bij (fun x hx => ⟨x, ((hmem_geA x).mp hx).1⟩) ?_ ?_ ?_
        · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hmem_geA x).mp hx).2.choose_spec⟩
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro v hv; exact ⟨v.1, (hmem_geA v.1).mpr ⟨v.2, v.2, (Finset.mem_filter.mp hv).2⟩, rfl⟩
      rw [h1, ← Set.ncard_coe_finset]; congr 1; ext v; simp
    have hC'card : C'.card + (geNeighborsFinset K C).card = C.card :=
      Finset.card_sdiff_add_card_eq_card (fun x hx => ((hmem_geA x).mp hx).1)
    have hm_eq := minLights_eq_card_sub_maxMatchingSize hd hK hC hTF
    have htb := hGE.2.2.2.2.2.2
    rw [Fintype.card_coe, ← hAcard] at htb
    have h2m : 2 * minLights K (C : Set (Pt d)) =
        C'.card + oddComponentsCount (unblockedGraph K ∅ C') := by
      rw [hm_eq, hodd_eq]
      have : maxMatchingSize (compatGraph K C) ≤ C.card := by omega
      omega
    have hmR : (minLights K (C : Set (Pt d)) : ℝ) =
        ((C'.card : ℝ) + (oddComponentsCount (unblockedGraph K ∅ C') : ℝ)) / 2 := by
      have : (2 : ℝ) * (minLights K (C : Set (Pt d)) : ℝ) =
          (C'.card : ℝ) + (oddComponentsCount (unblockedGraph K ∅ C') : ℝ) := by exact_mod_cast h2m
      linarith
    linarith
  -- Case 2: `geNeighborsFinset K C = ∅`!
  rw [Finset.not_nonempty_iff_eq_empty] at hAne
  -- First check if deleting some vertex `v ∈ C` preserves `minLights`:
  by_cases hred_v : ∃ v ∈ C, minLights K ((C.erase v : Finset (Pt d)) : Set (Pt d)) =
      minLights K (C : Set (Pt d))
  · rcases hred_v with ⟨v, hvC, hm_eq⟩
    have hCv_front : ((C.erase v : Finset (Pt d)) : Set (Pt d)) ⊆ frontier K :=
      (Finset.coe_subset.mpr (Finset.erase_subset v C)).trans hC
    have hTF_v : IsTriangleFree (compatGraph K (C.erase v)) := fun a b c hab hbc hac =>
      hTF ⟨a.1, Finset.mem_of_mem_erase a.2⟩ ⟨b.1, Finset.mem_of_mem_erase b.2⟩
        ⟨c.1, Finset.mem_of_mem_erase c.2⟩ hab hbc hac
    have hw := corollary_1_3_weak hd hK hCv_front hTF_v μ hμ
    have hv_not_hull : v ∉ convexHull ℝ ((C.erase v : Finset (Pt d)) : Set (Pt d)) := by
      convert hConv v hvC using 2
      ext x; simp [Finset.mem_erase]
    have hexp := lemma_finite_exposure hd hK hC hvC hv_not_hull μ hμ hSupp
    rw [hm_eq] at hw
    linarith
  -- Otherwise, `NonDomination K (C ∪ ∅) C` holds!
  push Not at hred_v
  have hND : NonDomination K (C ∪ ∅) C := by
    intro v hvC a haU hav
    rw [Finset.union_empty] at haU
    by_contra hdom
    push Not at hdom
    -- Every light of `a` illuminates `v`, so `minLights K (C.erase v) = minLights K C`!
    have ha_er : a ∈ C.erase v := Finset.mem_erase.mpr ⟨hav, haU⟩
    -- Obtain a minimum illuminating set `U` for `C.erase v`:
    have hne_lights : {n : ℕ | ∃ U : Finset (Pt d), U.card ≤ n ∧
        IlluminatesSet K U ((C.erase v : Finset (Pt d)) : Set (Pt d))}.Nonempty := by
      obtain ⟨t0, ht0⟩ := hK.2.2
      refine ⟨((C.erase v).image (fun x => t0 - x)).card,
        (C.erase v).image (fun x => t0 - x), le_rfl, fun x hx => ?_⟩
      refine ⟨t0 - x, Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx),
        sub_ne_zero.mpr (fun h => (hC (Finset.mem_of_mem_erase (Finset.mem_coe.mp hx))).2 (h ▸ ht0)),
        1, one_pos, ?_⟩
      rw [one_smul, show x + (t0 - x) = t0 by abel]; exact ht0
    have hU_spec := Nat.sInf_mem hne_lights
    rcases hU_spec with ⟨U, hUcard, hUlit⟩
    have hUlit_C : IlluminatesSet K U (C : Set (Pt d)) := by
      intro x hx
      by_cases hxv : x = v
      · subst hxv
        obtain ⟨u, huU, hua⟩ := hUlit a (Finset.mem_coe.mpr ha_er)
        exact ⟨u, huU, hdom u hua⟩
      · exact hUlit x (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxv, Finset.mem_coe.mp hx⟩))
    have hle1 : minLights K (C : Set (Pt d)) ≤ minLights K ((C.erase v : Finset (Pt d)) : Set (Pt d)) := by
      unfold minLights
      exact Nat.sInf_le ⟨U, hUcard, hUlit_C⟩
    have hle2 : minLights K ((C.erase v : Finset (Pt d)) : Set (Pt d)) ≤ minLights K (C : Set (Pt d)) := by
      have hneC : {n : ℕ | ∃ U : Finset (Pt d), U.card ≤ n ∧
          IlluminatesSet K U (C : Set (Pt d))}.Nonempty := ⟨U.card, U, le_rfl, hUlit_C⟩
      rcases Nat.sInf_mem hneC with ⟨U', hU'card, hU'lit⟩
      unfold minLights
      exact Nat.sInf_le ⟨U', hU'card, fun x hx => hU'lit x (Finset.coe_subset.mpr (Finset.erase_subset v C) hx)⟩
    exact hred_v v hvC (le_antisymm hle2 hle1)
  -- Apply `lemma_exclusive_patch` with `Q = ∅`, `C = C`, `i0, j0`:
  obtain ⟨Ω, hPatch, _⟩ := lemma_exclusive_patch hd hK (Q := ∅) (by simp) hC (by simp) hTF hND
    hi0C hj0C hij0 (fun q hq => (Finset.notMem_empty q hq).elim) 1 one_pos
  rcases hPatch with ⟨hΩopen, hΩsub, hΩne, hExcl, hNoCharge_i0, _, _, _, _⟩
  -- Since `geNeighborsFinset K C = ∅`, `2 * m(C) = C.card + oddComponentsCount (compatGraph K C)`!
  have hm_eq_o : 2 * minLights K (C : Set (Pt d)) = C.card + oddComponentsCount (compatGraph K C) := by
    have hAempty : geNeighbors (compatGraph K C) = ∅ := by
      ext v; simp only [Set.mem_empty_iff_false, iff_false]
      intro hvA
      have : v.1 ∈ geNeighborsFinset K C := (hmem_geA v.1).mpr ⟨v.2, v.2, hvA⟩
      rw [hAne] at this; exact Finset.notMem_empty _ this
    have htb := hGE.2.2.2.2.2.2
    rw [hAempty, Set.ncard_empty, add_zero, Fintype.card_coe] at htb
    have hiso_all : compatGraph K C ≃g
        (compatGraph K C).induce (geExposable (compatGraph K C) ∪ geRemainder (compatGraph K C)) :=
      { toFun := fun v => ⟨v, by
          rcases hGE.1 v with hE | hA | hR
          · exact Or.inl hE
          · rw [hAempty] at hA; exact hA.elim
          · exact Or.inr hR⟩
        invFun := fun v => v.1
        left_inv := fun _ => rfl
        right_inv := fun _ => Subtype.ext rfl
        map_rel_iff' := fun {_ _} => Iff.rfl }
    have hodd_all : oddComponentsCount (compatGraph K C) =
        oddComponentsCount ((compatGraph K C).induce (geExposable (compatGraph K C))) := by
      rw [oddComponentsCount_iso _ _ hiso_all]
      exact oddComponentsCount_union_disj (compatGraph K C) hGE.2.1.2.1 hGE.2.2.1 hGE.2.2.2.2.1
    rw [hodd_all, minLights_eq_card_sub_maxMatchingSize hd hK hC hTF]
    have : maxMatchingSize (compatGraph K C) ≤ C.card := by omega
    omega
  -- Apply `lemma_finite_reduction` with `Q = ∅`, `A = C`, and gain `c0 = 1 / (2 * (C.card + 1))` on `Ω`!
  let o := oddComponentsCount (compatGraph K C)
  let c0 : ℝ := 1 / (2 * ((C.card : ℝ) + 1))
  have hc0_pos : 0 < c0 := by positivity
  let ψ : Pt d → ℝ := fun t => ((C.card : ℝ) + (o : ℝ)) / 2 + if t ∈ Ω then c0 else 0
  have hψ_meas : Measurable ψ :=
    measurable_const.add (Measurable.ite hΩopen.measurableSet measurable_const measurable_const)
  have hψ_fin : (Set.range ψ).Finite := by
    refine ((Set.finite_singleton (((C.card : ℝ) + (o : ℝ)) / 2)).union
      (Set.finite_singleton (((C.card : ℝ) + (o : ℝ)) / 2 + c0))).subset ?_
    rintro _ ⟨t, rfl⟩
    dsimp only [ψ]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl (Set.mem_singleton_iff.mpr (by ring))
  have hfin : ∀ F : Finset (Pt d), (F : Set (Pt d)) ⊆ interior K →
      ∑ t ∈ F, ψ t ≤
        (((F + C).filter (fun x => x ∉ interior K + ((∅ : Finset (Pt d)) : Set (Pt d)))).card : ℝ) := by
    intro F hF
    have hdig := lemma_midpoint_digraph hd hK (Q := ∅) (by simp) hC (by simp) hTF hF
    let S : Finset (Pt d × Pt d × Pt d) :=
      (F ×ˢ (C ×ˢ C)).filter (fun e => onOddCycleAt K ∅ C F e.1 e.2.1 e.2.2)
    have hS_sel : ∀ e ∈ S, isSelectableArrow K ∅ C F e.1 e.2.1 e.2.2 := fun e he => by
      have hp := Finset.mem_filter.mp he
      exact oddCycle_arrow_selectable (Finset.mem_product.mp hp.1).1 hp.2
    obtain ⟨RA⟩ := lemma_roles hd hK (Q := ∅) (by simp) hC (by simp) hTF hF S hS_sel
    let isCharging : Pt d × Pt d × Pt d → Prop :=
      fun e => isTwoVertexPath K ∅ C F (RA.termS e) e.2.2 e.2.1
    let ChargedAt : Pt d → Finset (Pt d) := fun t =>
      C.filter (fun b =>
        ∃ e ∈ S, RA.termS e = t ∧ isTwoVertexPath K ∅ C F t e.2.2 e.2.1 ∧ e.2.2 = b)
    let UnchargedAt : Pt d → Finset (Pt d) := fun t =>
      C.filter (fun b =>
        isPathStart K ∅ C F t b ∧
        ¬ ∃ e ∈ S, RA.termS e = t ∧ isTwoVertexPath K ∅ C F t e.2.2 e.2.1 ∧ e.2.2 = b)
    let TransFrom : Pt d → Finset (Pt d × Pt d × Pt d) := fun t =>
      S.filter (fun e => e.1 = t ∧ isCharging e)
    have hW_eq : ∀ t : Pt d, activeSet K ∅ C t = C := fun t => by
      ext x; simp [activeSet, inactiveSet]
    have hpath_split : ∀ t ∈ F, numDirectedPaths K ∅ C F t = (UnchargedAt t).card + (ChargedAt t).card := by
      intro t _ht
      unfold numDirectedPaths
      rw [hW_eq t]
      have hdisj : Disjoint (UnchargedAt t) (ChargedAt t) := by
        rw [Finset.disjoint_left]; intro b h1 h2
        exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
      have hunion : UnchargedAt t ∪ ChargedAt t = C.filter (fun i => isPathStart K ∅ C F t i) := by
        ext b; simp only [UnchargedAt, ChargedAt, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hb, hs, _⟩ | ⟨hb, e, _, _, h2v, rfl⟩)
          · exact ⟨hb, hs⟩
          · exact ⟨hb, (hW_eq t).symm ▸ hb, h2v.2.1⟩
        · rintro ⟨hb, hs⟩
          by_cases hc : ∃ e ∈ S, RA.termS e = t ∧ isTwoVertexPath K ∅ C F t e.2.2 e.2.1 ∧ e.2.2 = b
          · exact Or.inr ⟨hb, hc⟩
          · exact Or.inl ⟨hb, hs, hc⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hcharge_sum : ∑ t ∈ F, (ChargedAt t).card = ∑ t ∈ F, (TransFrom t).card := by
      have hLHS : ∑ t ∈ F, (ChargedAt t).card = (S.filter isCharging).card := by
        have hfib : ∀ t ∈ F, (ChargedAt t).card = (S.filter (fun e => RA.termS e = t ∧ isCharging e)).card := by
          intro t _ht
          refine Finset.card_bij (fun b hb => Classical.choose (Finset.mem_filter.mp hb).2) ?_ ?_ ?_
          · intro b hb
            rcases Classical.choose_spec (Finset.mem_filter.mp hb).2 with ⟨heS, hts, h2v, _⟩
            refine Finset.mem_filter.mpr ⟨heS, hts, ?_⟩
            show isTwoVertexPath K ∅ C F (RA.termS _) _ _
            rw [hts]; exact h2v
          · intro b₁ hb₁ b₂ hb₂ hEq
            have h1 := (Classical.choose_spec (Finset.mem_filter.mp hb₁).2).2.2.2
            have h2 := (Classical.choose_spec (Finset.mem_filter.mp hb₂).2).2.2.2
            rw [← h1, ← h2, hEq]
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨heS, hts, hch⟩
            have h2v : isTwoVertexPath K ∅ C F t e.2.2 e.2.1 := hts ▸ hch
            have hbC : e.2.2 ∈ ChargedAt t :=
              Finset.mem_filter.mpr ⟨hW_eq t ▸ h2v.1.2.1, e, heS, hts, h2v, rfl⟩
            refine ⟨e.2.2, hbC, ?_⟩
            rcases Classical.choose_spec (Finset.mem_filter.mp hbC).2 with ⟨he'S, hts', h2v', hbEq⟩
            have h2v'_arr := h2v'.1
            rw [hbEq] at h2v'_arr
            have haEq : (Classical.choose (Finset.mem_filter.mp hbC).2).2.1 = e.2.1 :=
              hdig.2.2.2.2.1 t _ht e.2.2 _ _ h2v'_arr h2v.1
            exact RA.charge_inj _ he'S e heS (by rw [hts']; exact h2v') hch (hts'.trans hts.symm) hbEq haEq
        rw [Finset.sum_congr rfl hfib]
        have hbi : (S.filter isCharging) =
            F.biUnion (fun t => S.filter (fun e => RA.termS e = t ∧ isCharging e)) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_biUnion]
          constructor
          · rintro ⟨heS, hch⟩; exact ⟨RA.termS e, (RA.term_spec e heS).2.1, heS, rfl, hch⟩
          · rintro ⟨_, _, heS, _, hch⟩; exact ⟨heS, hch⟩
        rw [hbi, Finset.card_biUnion]
        intro t₁ _ t₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      have hRHS : ∑ t ∈ F, (TransFrom t).card = (S.filter isCharging).card := by
        have hbi : (S.filter isCharging) = F.biUnion TransFrom := by
          ext e; simp only [TransFrom, Finset.mem_filter, Finset.mem_biUnion]
          constructor
          · rintro ⟨heS, hch⟩
            exact ⟨e.1, (Finset.mem_product.mp (Finset.mem_filter.mp heS).1).1, heS, rfl, hch⟩
          · rintro ⟨_, _, heS, _, hch⟩; exact ⟨heS, hch⟩
        rw [hbi, Finset.card_biUnion]
        intro t₁ _ t₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      exact hLHS.trans hRHS.symm
    -- Connected components of `G = compatGraph K C`:
    let G := compatGraph K C
    let compOf : G.ConnectedComponent → Finset (Pt d) := fun c =>
      C.filter (fun x => ∃ hx : x ∈ C, (⟨x, hx⟩ : C) ∈ c.supp)
    have hcomp_inj : Function.Injective compOf := by
      intro c₁ c₂ hEq
      obtain ⟨u, hu⟩ := c₁.nonempty_supp
      have h1 : u.1 ∈ compOf c₁ := Finset.mem_filter.mpr ⟨u.2, u.2, hu⟩
      rw [hEq] at h1
      exact hu.symm.trans (Finset.mem_filter.mp h1).2.choose_spec
    have hcomp_card : ∀ c : G.ConnectedComponent, (compOf c).card = c.supp.ncard := by
      intro c
      have h1 : (compOf c).card = (Finset.univ.filter (fun u : C => u ∈ c.supp)).card := by
        refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
        · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.choose_spec⟩
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro u hu; exact ⟨u.1, Finset.mem_filter.mpr ⟨u.2, u.2, (Finset.mem_filter.mp hu).2⟩, rfl⟩
      rw [h1, ← Set.ncard_coe_finset]; congr 1; ext u; simp
    let Comps : Finset (Finset (Pt d)) := Finset.univ.image compOf
    have hComps_disj : ∀ M₁ ∈ Comps, ∀ M₂ ∈ Comps, M₁ ≠ M₂ → Disjoint M₁ M₂ := by
      intro M₁ h1 M₂ h2 hne
      rcases Finset.mem_image.mp h1 with ⟨c₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨c₂, _, rfl⟩
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact hne (congrArg compOf ((Finset.mem_filter.mp hx1).2.choose_spec.symm.trans
        (Finset.mem_filter.mp hx2).2.choose_spec))
    have hComps_cover : ∀ x ∈ C, ∃ M ∈ Comps, x ∈ M := fun x hx =>
      ⟨compOf (G.connectedComponentMk ⟨x, hx⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_filter.mpr ⟨hx, hx, rfl⟩⟩
    have hOdd_sum : (∑ M ∈ Comps, if Odd M.card then 1 else 0) = o := by
      rw [Finset.sum_boole, Nat.cast_id]
      have hEq : Comps.filter (fun M => Odd M.card) =
          (Finset.univ.filter (fun c : G.ConnectedComponent => Odd c.supp.ncard)).image compOf := by
        ext M; simp only [Comps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨c, rfl⟩, hodd⟩; exact ⟨c, (hcomp_card c) ▸ hodd, rfl⟩
        · rintro ⟨c, hodd, rfl⟩; exact ⟨⟨c, rfl⟩, (hcomp_card c).symm ▸ hodd⟩
      rw [hEq, Finset.card_image_of_injective _ hcomp_inj]
      change (Finset.univ.filter (fun c : G.ConnectedComponent => Odd c.supp.ncard)).card =
        Set.ncard {c : G.ConnectedComponent | Odd c.supp.ncard}
      rw [← Set.ncard_coe_finset]; congr 1; ext c; simp
    -- Per-component surplus `Δ_M(t) = |(UnchargedAt t) ∩ M| + |{e ∈ TransFrom t | e.2.1 ∈ M}| - (if Odd M.card then 1 else 0)`:
    -- Key fact: at any `t ∈ F` and any `M ∈ Comps`, if `(UnchargedAt t ∩ M) = ∅`:
    --   - EVERY arrow of EVERY directed odd cycle in `M` MUST charge (`isCharging`)!
    --   - Consequently, if `Odd M.card` OR `∃ e ∈ TransFrom t, e.2.1 ∈ M`, then `|{e ∈ TransFrom t | e.2.1 ∈ M}| ≥ 5`!
    have hno_unch_all_charge : ∀ t ∈ F, ∀ M ∈ Comps,
        ((UnchargedAt t).filter (fun x => x ∈ M)).card = 0 →
        ∀ e ∈ S, e.1 = t → e.2.1 ∈ M → isCharging e := by
      intro t ht M hM hzero e heS htEq heM
      by_contra hnc
      -- Since `Q = ∅`, `inactiveSet = ∅` and `UnchargedAt t ∩ M = ∅`, so `stepBack` never stops inside `M`!
      have hM_closed : ∀ u ∈ M, ∀ v : Pt d,
          (shiftArrow K ∅ C F t u v → v ∈ M) ∧ (shiftArrow K ∅ C F t v u → v ∈ M) := by
        intro u huM v
        rcases Finset.mem_image.mp hM with ⟨c, _, rfl⟩
        have huC := (Finset.mem_filter.mp huM).1
        have huc := (Finset.mem_filter.mp huM).2.choose_spec
        constructor
        · intro huv
          have hvC : v ∈ C := hW_eq t ▸ huv.1
          have hadj : G.Adj ⟨u, huC⟩ ⟨v, hvC⟩ := (hdig.2.2.2.2.2 t ht u v huv).1
          exact Finset.mem_filter.mpr ⟨hvC, hvC, (SimpleGraph.ConnectedComponent.sound hadj.symm.reachable).trans huc⟩
        · intro hvu
          have hvC : v ∈ C := hW_eq t ▸ hvu.2.1
          have hadj : G.Adj ⟨v, hvC⟩ ⟨u, huC⟩ := (hdig.2.2.2.2.2 t ht v u hvu).1
          exact Finset.mem_filter.mpr ⟨hvC, hvC, (SimpleGraph.ConnectedComponent.sound hadj.reachable).trans huc⟩
      have hM_starts : ∀ u ∈ M, (∀ v, ¬ shiftArrow K ∅ C F t v u) →
          ∃ e' ∈ S, RA.termS e' = t ∧ isTwoVertexPath K ∅ C F t e'.2.2 e'.2.1 ∧ e'.2.2 = u := by
        intro u huM hno
        have huC : u ∈ C := by
          rcases Finset.mem_image.mp hM with ⟨c, _, rfl⟩; exact (Finset.mem_filter.mp huM).1
        by_contra hnot
        have huU : u ∈ (UnchargedAt t).filter (fun x => x ∈ M) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨huC, ⟨(hW_eq t).symm ▸ huC, hno⟩, hnot⟩, huM⟩
        exact Finset.notMem_empty u ((Finset.card_eq_zero.mp hzero) ▸ huU)
      have hM_ends : ∀ u ∈ M, (∀ v, ¬ shiftArrow K ∅ C F t u v) →
          ∃ e' ∈ S, RA.termS e' = t ∧ isTwoVertexPath K ∅ C F t e'.2.2 e'.2.1 ∧ e'.2.1 = u := by
        intro u huM hno
        have hwalk : ∀ n : ℕ, ∃ (m : ℕ) (g : ℕ → Pt d),
            m ≤ n ∧ g 0 = u ∧ (∀ i ≤ m, g i ∈ M) ∧
            (∀ i < m, shiftArrow K ∅ C F t (g (i + 1)) (g i)) ∧
            (m = n ∨ ∀ v, ¬ shiftArrow K ∅ C F t v (g m)) := by
          intro n
          induction n with
          | zero => exact ⟨0, fun _ => u, le_rfl, rfl, fun _ _ => huM, fun _ h => (Nat.not_lt_zero _ h).elim, Or.inl rfl⟩
          | succ n ih =>
            rcases ih with ⟨m, g, hmn, hg0, hgM, hgarr, hterm | hstop⟩
            · by_cases hex : ∃ v, shiftArrow K ∅ C F t v (g m)
              · rcases hex with ⟨v, hv⟩
                let g' : ℕ → Pt d := fun i => if i ≤ m then g i else v
                refine ⟨m + 1, g', by omega, by simp [g', hg0], ?_, ?_, Or.inl (by omega)⟩
                · intro i hi
                  by_cases him : i ≤ m
                  · simp [g', him, hgM i him]
                  · simp [g', him]; exact (hM_closed (g m) (hgM m le_rfl) v).2 hv
                · intro i hi
                  by_cases him : i < m
                  · have h1 : i ≤ m := him.le; have h2 : i + 1 ≤ m := him
                    simp [g', h1, h2, hgarr i him]
                  · have himEq : i = m := by omega
                    subst himEq; simp [g', hv]
              · push Not at hex; exact ⟨m, g, by omega, hg0, hgM, hgarr, Or.inr hex⟩
            · exact ⟨m, g, by omega, hg0, hgM, hgarr, Or.inr hstop⟩
        rcases hwalk M.card with ⟨m, g, _, hg0, hgM, hgarr, hEq | hstop⟩
        · exfalso
          have hnotinj : ¬ Set.InjOn g (Finset.range (M.card + 1)) := by
            intro hinj
            have hsub : (Finset.range (M.card + 1)).image g ⊆ M := by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
              exact hgM i (by rw [Finset.mem_range] at hi; omega)
            have hle := Finset.card_le_card hsub
            rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hle; omega
          unfold Set.InjOn at hnotinj; push Not at hnotinj
          rcases hnotinj with ⟨i, hi, j, hj, hgEq, hij⟩
          rw [Finset.mem_coe, Finset.mem_range] at hi hj
          wlog hlt : i < j generalizing i j
          · exact this j hj i hi hgEq.symm hij.symm (by omega)
          have hdesc : ∀ r ≤ i, g (j - r) = g (i - r) := by
            intro r hr; induction r with
            | zero => simpa using hgEq.symm
            | succ r ih =>
              have h1 := hgarr (j - (r + 1)) (by omega); have h2 := hgarr (i - (r + 1)) (by omega)
              have hje : j - (r + 1) + 1 = j - r := by omega
              have hie : i - (r + 1) + 1 = i - r := by omega
              rw [hje] at h1; rw [hie] at h2; rw [ih (by omega)] at h1
              exact hdig.2.2.2.2.1 t ht (g (i - r)) _ _ h1 h2
          have h0 : g (j - i) = u := by simpa [hg0] using hdesc i le_rfl
          have harr := hgarr (j - i - 1) (by omega)
          have hje : j - i - 1 + 1 = j - i := by omega
          rw [hje, h0] at harr; exact hno _ harr
        · obtain ⟨e', he'S, hts', h2v', he2'⟩ := hM_starts (g m) (hgM m le_rfl) hstop
          cases m with
          | zero =>
            rw [hg0] at he2'; rw [he2'] at h2v'; exact (hno e'.2.1 h2v'.1).elim
          | succ m' =>
            have hlast := hgarr m' (Nat.lt_succ_self m')
            have hweq : e'.2.1 = g m' := hdig.2.2.2.2.1 t ht (g (m' + 1)) e'.2.1 (g m') (he2' ▸ h2v'.1) hlast
            cases m' with
            | zero => exact ⟨e', he'S, hts', h2v', hweq.trans hg0⟩
            | succ m'' =>
              have hprev := hgarr m'' (by omega)
              rw [← hweq] at hprev; exact (h2v'.2.2 (g m'') hprev).elim
      -- Build infinite injective sequence `g : ℕ → Role d` inside `M ×ˢ {false, true}`, contradiction!
      let hasChargedAt : Role d → Prop := fun ρ =>
        ∃ e' ∈ S, RA.termS e' = t ∧ isTwoVertexPath K ∅ C F t e'.2.2 e'.2.1 ∧
          if ρ.2 then ρ.1 = e'.2.2 else ρ.1 = e'.2.1
      have hstep_ex : ∀ ρ : Role d, hasChargedAt ρ →
          ∃ ρ' : Role d, ρ'.2 = ρ.2 ∧
            ∃ e' ∈ S, RA.termS e' = t ∧ isTwoVertexPath K ∅ C F t e'.2.2 e'.2.1 ∧
              if ρ.2 then
                ρ.1 = e'.2.2 ∧ ρ'.1 ≠ e'.2.1 ∧ shiftArrow K ∅ C F e'.1 e'.2.2 ρ'.1 ∧
                hasRole K ∅ C F t ρ' ∧ AreCompatible K e'.2.2 ρ'.1
              else
                ρ.1 = e'.2.1 ∧ ρ'.1 ≠ e'.2.2 ∧ shiftArrow K ∅ C F e'.1 ρ'.1 e'.2.1 ∧
                hasRole K ∅ C F t ρ' ∧ AreCompatible K ρ'.1 e'.2.1 := by
        intro ρ ⟨e', he'S, hts', h2v', hm'⟩
        have hsel := hS_sel e' he'S
        have hsupp := RA.supp_spec e' he'S (hts'.symm ▸ h2v')
        cases hdir : ρ.2
        · simp only [hdir, Bool.false_eq_true, ite_false] at hm'
          rcases hsel.2.2.1 with ⟨x, hxb, hxa⟩
          have hsx := hsupp.1 x hxb hxa; rw [hts'] at hsx
          exact ⟨(x, false), rfl, e', he'S, hts', h2v', by
            simp only [Bool.false_eq_true, ite_false]; exact ⟨hm', hxb, hxa, hsx.1, hsx.2.1⟩⟩
        · simp only [hdir, ite_true] at hm'
          rcases hsel.2.2.2 with ⟨z, hza, hbz⟩
          have hsz := hsupp.2 z hza hbz; rw [hts'] at hsz
          exact ⟨(z, true), rfl, e', he'S, hts', h2v', by
            simp only [ite_true]; exact ⟨hm', hza, hbz, hsz.1, hsz.2.1⟩⟩
      let stepBack : Role d → Role d := fun ρ =>
        if h : hasChargedAt ρ then Classical.choose (hstep_ex ρ h) else (0, false)
      have hstep_inj : ∀ ρ₁ ρ₂, hasChargedAt ρ₁ → hasChargedAt ρ₂ →
          stepBack ρ₁ = stepBack ρ₂ → ρ₁ = ρ₂ := by
        intro ρ₁ ρ₂ hc1 hc2 hEq
        simp only [stepBack, dif_pos hc1, dif_pos hc2] at hEq
        let ρ' := Classical.choose (hstep_ex ρ₁ hc1)
        have hs1 : ρ'.2 = ρ₁.2 ∧ ∃ e' ∈ S, RA.termS e' = t ∧ isTwoVertexPath K ∅ C F t e'.2.2 e'.2.1 ∧
            if ρ₁.2 then
              ρ₁.1 = e'.2.2 ∧ ρ'.1 ≠ e'.2.1 ∧ shiftArrow K ∅ C F e'.1 e'.2.2 ρ'.1 ∧
              hasRole K ∅ C F t ρ' ∧ AreCompatible K e'.2.2 ρ'.1
            else
              ρ₁.1 = e'.2.1 ∧ ρ'.1 ≠ e'.2.2 ∧ shiftArrow K ∅ C F e'.1 ρ'.1 e'.2.1 ∧
              hasRole K ∅ C F t ρ' ∧ AreCompatible K ρ'.1 e'.2.1 := Classical.choose_spec (hstep_ex ρ₁ hc1)
        have hs2 : ρ'.2 = ρ₂.2 ∧ ∃ e' ∈ S, RA.termS e' = t ∧ isTwoVertexPath K ∅ C F t e'.2.2 e'.2.1 ∧
            if ρ₂.2 then
              ρ₂.1 = e'.2.2 ∧ ρ'.1 ≠ e'.2.1 ∧ shiftArrow K ∅ C F e'.1 e'.2.2 ρ'.1 ∧
              hasRole K ∅ C F t ρ' ∧ AreCompatible K e'.2.2 ρ'.1
            else
              ρ₂.1 = e'.2.1 ∧ ρ'.1 ≠ e'.2.2 ∧ shiftArrow K ∅ C F e'.1 ρ'.1 e'.2.1 ∧
              hasRole K ∅ C F t ρ' ∧ AreCompatible K ρ'.1 e'.2.1 := by
          have := Classical.choose_spec (hstep_ex ρ₂ hc2)
          rwa [← hEq] at this
        rcases hs1 with ⟨hd1, e₁, he₁, hts₁, h2v₁, hb1⟩
        rcases hs2 with ⟨hd2, e₂, he₂, hts₂, h2v₂, hb2⟩
        have hdir : ρ₁.2 = ρ₂.2 := hd1.symm.trans hd2
        by_cases hd' : ρ₁.2 = true
        · have hd2' : ρ₂.2 = true := hdir.symm.trans hd'
          simp only [hd', ite_true] at hb1; simp only [hd2', ite_true] at hb2
          have heEq := (RA.supp_disj_ext t ht).2 e₁ he₁ e₂ he₂ hts₁ hts₂ h2v₁ h2v₂
            (Or.inr ⟨ρ'.1, hb1.2.1, hb2.2.1, hb1.2.2.1, hb2.2.2.1⟩)
          exact Prod.ext (hb1.1.trans ((congrArg (fun x => x.2.2) heEq).trans hb2.1.symm)) hdir
        · have hd1f : ρ₁.2 = false := Bool.eq_false_iff.mpr hd'
          have hd2f : ρ₂.2 = false := hdir.symm.trans hd1f
          simp only [hd1f, Bool.false_eq_true, ite_false] at hb1
          simp only [hd2f, Bool.false_eq_true, ite_false] at hb2
          have heEq := (RA.supp_disj_ext t ht).2 e₁ he₁ e₂ he₂ hts₁ hts₂ h2v₁ h2v₂
            (Or.inl ⟨ρ'.1, hb1.2.1, hb2.2.1, hb1.2.2.1, hb2.2.2.1⟩)
          exact Prod.ext (hb1.1.trans ((congrArg (fun x => x.2.1) heEq).trans hb2.1.symm)) hdir
      have hstep_ne_ext : ∀ ρ, hasChargedAt ρ → stepBack ρ ≠ RA.extRole e := by
        intro ρ hc hEq
        simp only [stepBack, dif_pos hc] at hEq
        have hs := Classical.choose_spec (hstep_ex ρ hc)
        rw [hEq] at hs
        rcases hs with ⟨hdir, e₂, he₂, hts₂, h2v₂, hbody⟩
        cases hd' : ρ.2
        · simp only [hd', Bool.false_eq_true, ite_false] at hbody
          exact (RA.supp_disj_ext t ht).1 e heS htEq hnc e₂ he₂ hts₂ h2v₂ |>.1
            (RA.extRole e).1 hbody.2.1 hbody.2.2.1 (Prod.ext rfl (hdir.trans hd'))
        · simp only [hd', ite_true] at hbody
          exact (RA.supp_disj_ext t ht).1 e heS htEq hnc e₂ he₂ hts₂ h2v₂ |>.2
            (RA.extRole e).1 hbody.2.1 hbody.2.2.1 (Prod.ext rfl (hdir.trans hd'))
      have hM_hasCharged : ∀ ρ : Role d, ρ.1 ∈ M → hasRole K ∅ C F t ρ → hasChargedAt ρ := by
        intro ρ hρM hrole
        have hnotI : ρ.1 ∉ inactiveSet K ∅ C t := by simp [inactiveSet]
        have hpath := hrole.2.resolve_left hnotI
        cases hd' : ρ.2
        · simp only [hd', Bool.false_eq_true, ite_false] at hpath
          obtain ⟨e', he'S, hts', h2v', h1⟩ := hM_ends ρ.1 hρM hpath.2
          exact ⟨e', he'S, hts', h2v', by simp [hd', h1]⟩
        · simp only [hd', ite_true] at hpath
          obtain ⟨e', he'S, hts', h2v', h2⟩ := hM_starts ρ.1 hρM hpath.2
          exact ⟨e', he'S, hts', h2v', by simp [hd', h2]⟩
      let seq : ℕ → Role d := fun n => stepBack^[n] (RA.extRole e)
      have hseq_in : ∀ n, (seq n).1 ∈ M ∧ hasRole K ∅ C F t (seq n) ∧ hasChargedAt (seq n) := by
        intro n
        induction n with
        | zero =>
          have hext := RA.ext_spec e heS hnc
          dsimp only at hext; rw [htEq] at hext
          have hρ0M : (RA.extRole e).1 ∈ M := by
            rcases Finset.mem_image.mp hM with ⟨c, _, rfl⟩
            have haC := (Finset.mem_filter.mp heM).1
            have hac := (Finset.mem_filter.mp heM).2.choose_spec
            cases hd' : (RA.extRole e).2
            · simp only [hd', Bool.false_eq_true, ite_false] at hext
              have hbM := (hM_closed e.2.1 heM e.2.2).1 (htEq ▸ (hS_sel e heS).2.1)
              have hbC := (Finset.mem_filter.mp hbM).1
              have hbc := (Finset.mem_filter.mp hbM).2.choose_spec
              have hadj : G.Adj ⟨(RA.extRole e).1, hext.1⟩ ⟨e.2.2, hbC⟩ := hext.2.2.2.2.2.1
              exact Finset.mem_filter.mpr ⟨hext.1, hext.1,
                (SimpleGraph.ConnectedComponent.sound hadj.reachable).trans hbc⟩
            · simp only [hd', ite_true] at hext
              have hadj : G.Adj ⟨e.2.1, haC⟩ ⟨(RA.extRole e).1, hext.1⟩ := hext.2.2.2.2.2.1
              exact Finset.mem_filter.mpr ⟨hext.1, hext.1,
                (SimpleGraph.ConnectedComponent.sound hadj.symm.reachable).trans hac⟩
          exact ⟨hρ0M, hext.2.2.2.1, hM_hasCharged _ hρ0M hext.2.2.2.1⟩
        | succ n ih =>
          rcases ih with ⟨hM_n, _, hc_n⟩
          have hstep_eq : seq (n + 1) = stepBack (seq n) := Function.iterate_succ_apply' stepBack n _
          rw [hstep_eq]
          simp only [stepBack, dif_pos hc_n]
          have hs := Classical.choose_spec (hstep_ex (seq n) hc_n)
          generalize Classical.choose (hstep_ex (seq n) hc_n) = nxt at hs ⊢
          rcases Finset.mem_image.mp hM with ⟨c, _, rfl⟩
          have hsnC := (Finset.mem_filter.mp hM_n).1
          have hsnc := (Finset.mem_filter.mp hM_n).2.choose_spec
          rcases hs with ⟨_, e', _, _, _, hbody⟩
          by_cases hd' : (seq n).2 = true
          · simp only [hd', ite_true] at hbody
            have hC' : nxt.1 ∈ C := hbody.2.2.2.1.1
            have hadj : G.Adj ⟨(seq n).1, hsnC⟩ ⟨nxt.1, hC'⟩ := by
              have hcompat : AreCompatible K e'.2.2 nxt.1 := hbody.2.2.2.2
              rw [← hbody.1] at hcompat
              exact hcompat
            have hM' : nxt.1 ∈ compOf c :=
              Finset.mem_filter.mpr ⟨hC', hC', (SimpleGraph.ConnectedComponent.sound hadj.symm.reachable).trans hsnc⟩
            exact ⟨hM', hbody.2.2.2.1, hM_hasCharged nxt hM' hbody.2.2.2.1⟩
          · have hdf : (seq n).2 = false := Bool.eq_false_iff.mpr hd'
            simp only [hdf, Bool.false_eq_true, ite_false] at hbody
            have hC' : nxt.1 ∈ C := hbody.2.2.2.1.1
            have hadj : G.Adj ⟨nxt.1, hC'⟩ ⟨(seq n).1, hsnC⟩ := by
              have hcompat : AreCompatible K nxt.1 e'.2.1 := hbody.2.2.2.2
              rw [← hbody.1] at hcompat
              exact hcompat
            have hM' : nxt.1 ∈ compOf c :=
              Finset.mem_filter.mpr ⟨hC', hC', (SimpleGraph.ConnectedComponent.sound hadj.reachable).trans hsnc⟩
            exact ⟨hM', hbody.2.2.2.1, hM_hasCharged nxt hM' hbody.2.2.2.1⟩
      have hseq_inj : Function.Injective seq := by
        have haux : ∀ i j : ℕ, i < j → seq i ≠ seq j := by
          intro i j hlt hEq
          have hdesc : ∀ r ≤ i, seq (j - r) = seq (i - r) := by
            intro r hr; induction r with
            | zero => simpa using hEq.symm
            | succ r ih =>
              have h1 : seq (j - r) = stepBack (seq (j - (r + 1))) := by
                have hje : j - r = (j - (r + 1)) + 1 := by omega
                rw [hje]; exact Function.iterate_succ_apply' stepBack _ _
              have h2 : seq (i - r) = stepBack (seq (i - (r + 1))) := by
                have hie : i - r = (i - (r + 1)) + 1 := by omega
                rw [hie]; exact Function.iterate_succ_apply' stepBack _ _
              have hEq' := ih (by omega)
              rw [h1, h2] at hEq'
              exact hstep_inj _ _ (hseq_in _).2.2 (hseq_in _).2.2 hEq'
          have h0 : seq (j - i) = RA.extRole e := by simpa [seq] using hdesc i le_rfl
          have hji : j - i = (j - i - 1) + 1 := by omega
          rw [hji, show seq ((j - i - 1) + 1) = stepBack (seq (j - i - 1)) from
            Function.iterate_succ_apply' stepBack _ _] at h0
          exact hstep_ne_ext _ (hseq_in _).2.2 h0
        intro i j hEq
        rcases lt_trichotomy i j with hlt | heq | hgt
        · exact (haux i j hlt hEq).elim
        · exact heq
        · exact (haux j i hgt hEq.symm).elim
      have hsub : (Finset.range (2 * C.card + 1)).image seq ⊆ C ×ˢ ({false, true} : Finset Bool) := by
        intro ρ hρ; rcases Finset.mem_image.mp hρ with ⟨n, _, rfl⟩
        refine Finset.mem_product.mpr ⟨(hseq_in n).2.1.1, ?_⟩
        cases (seq n).2 <;> simp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hseq_inj, Finset.card_range,
        Finset.card_product, Finset.card_pair (by decide)] at hle
      omega
    -- Deduce per-component nonnegativity AND `T_M ≥ 1 → Δ_M ≥ 1`!
    let gM : Pt d → Finset (Pt d) → ℕ := fun t M => ((UnchargedAt t).filter (fun x => x ∈ M)).card
    let TM : Pt d → Finset (Pt d) → ℕ := fun t M => ((TransFrom t).filter (fun e => e.2.1 ∈ M)).card
    have hcomp_nonneg : ∀ t ∈ F, ∀ M ∈ Comps,
        (if Odd M.card then 1 else 0) ≤ gM t M + TM t M := by
      intro t ht M hM
      split_ifs with hodd
      · by_cases hg0 : gM t M = 0
        · -- `M` has an odd cycle `f`, whose arrows are all in `S` and all charge -> `TM t M ≥ 3 ≥ 1`!
          have hM_closed : ∀ u ∈ M, ∀ v : Pt d,
              (shiftArrow K ∅ C F t u v → v ∈ M) ∧ (shiftArrow K ∅ C F t v u → v ∈ M) := by
            intro u huM v
            rcases Finset.mem_image.mp hM with ⟨c, _, rfl⟩
            have huC := (Finset.mem_filter.mp huM).1
            have huc := (Finset.mem_filter.mp huM).2.choose_spec
            constructor
            · intro huv
              have hvC : v ∈ C := hW_eq t ▸ huv.1
              have hadj : G.Adj ⟨u, huC⟩ ⟨v, hvC⟩ := (hdig.2.2.2.2.2 t ht u v huv).1
              exact Finset.mem_filter.mpr ⟨hvC, hvC, (SimpleGraph.ConnectedComponent.sound hadj.symm.reachable).trans huc⟩
            · intro hvu
              have hvC : v ∈ C := hW_eq t ▸ hvu.2.1
              have hadj : G.Adj ⟨v, hvC⟩ ⟨u, huC⟩ := (hdig.2.2.2.2.2 t ht v u hvu).1
              exact Finset.mem_filter.mpr ⟨hvC, hvC, (SimpleGraph.ConnectedComponent.sound hadj.reachable).trans huc⟩
          obtain ⟨k, f, hk_odd, hk_ge3, hfinj, hfM, hfarr⟩ :=
            exists_oddCycle_in_odd_component hodd hM_closed
              (hdig.2.2.2.1 t ht) (hdig.2.2.2.2.1 t ht)
              (fun u huM hno => by
                have huC : u ∈ C := by
                  rcases Finset.mem_image.mp hM with ⟨c, _, rfl⟩; exact (Finset.mem_filter.mp huM).1
                have hc : ∃ e ∈ S, RA.termS e = t ∧ isTwoVertexPath K ∅ C F t e.2.2 e.2.1 ∧ e.2.2 = u := by
                  by_contra hnot
                  have huU : u ∈ (UnchargedAt t).filter (fun x => x ∈ M) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨huC, ⟨(hW_eq t).symm ▸ huC, hno⟩, hnot⟩, huM⟩
                  exact Finset.notMem_empty u ((Finset.card_eq_zero.mp hg0) ▸ huU)
                rcases hc with ⟨e, _, _, h2v, huEq⟩
                rw [huEq] at h2v
                exact ⟨e.2.1, (hM_closed u huM e.2.1).1 h2v.1, h2v⟩)
          have hMC : M ⊆ C := by
            rcases Finset.mem_image.mp hM with ⟨c, _, rfl⟩; exact Finset.filter_subset _ _
          let e0 : Pt d × Pt d × Pt d := (t, f ⟨0, by omega⟩, f (finSucc ⟨0, by omega⟩))
          have he0S : e0 ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨ht, Finset.mem_product.mpr ⟨hMC (hfM _), hMC (hfM _)⟩⟩,
             ⟨k, f, hk_odd, hk_ge3, hfinj, hfarr, ⟨0, by omega⟩, rfl, rfl⟩⟩
          have hch := hno_unch_all_charge t ht M hM hg0 e0 he0S rfl (hfM _)
          have hmem : e0 ∈ (TransFrom t).filter (fun e => e.2.1 ∈ M) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he0S, rfl, hch⟩, hfM _⟩
          have hpos : 0 < TM t M := Finset.card_pos.mpr ⟨e0, hmem⟩
          omega
        · omega
      · exact Nat.zero_le _
    have hcomp_T_pos : ∀ s ∈ F, ∀ M ∈ Comps, 1 ≤ TM s M →
        (if Odd M.card then 1 else 0) + 1 ≤ gM s M + TM s M := by
      intro s hs M hM hTpos
      by_cases hg0 : gM s M = 0
      · -- Since `TM s M ≥ 1`, there is an odd cycle `f` at `s` inside `M`, of length ≥ 3 (actually ≥ 5),
        -- and ALL its arrows charge -> `TM s M ≥ 3`, so `(if Odd then 1 else 0) + 1 ≤ 2 ≤ 3 ≤ TM s M`!
        obtain ⟨e0, he0⟩ := Finset.card_pos.mp hTpos
        have he0S := (Finset.mem_filter.mp (Finset.mem_filter.mp he0).1).1
        have hsEq := (Finset.mem_filter.mp (Finset.mem_filter.mp he0).1).2.1
        have he0M := (Finset.mem_filter.mp he0).2
        rcases (Finset.mem_filter.mp he0S).2 with ⟨k, f, hk_odd, hk_ge3, hfinj, hfarr, r0, hr0a, _⟩
        have hM_closed : ∀ u ∈ M, ∀ v : Pt d,
            (shiftArrow K ∅ C F s u v → v ∈ M) ∧ (shiftArrow K ∅ C F s v u → v ∈ M) := by
          intro u huM v
          rcases Finset.mem_image.mp hM with ⟨c, _, rfl⟩
          have huC := (Finset.mem_filter.mp huM).1
          have huc := (Finset.mem_filter.mp huM).2.choose_spec
          constructor
          · intro huv
            have hvC : v ∈ C := hW_eq s ▸ huv.1
            have hadj : G.Adj ⟨u, huC⟩ ⟨v, hvC⟩ := (hdig.2.2.2.2.2 s hs u v huv).1
            exact Finset.mem_filter.mpr ⟨hvC, hvC, (SimpleGraph.ConnectedComponent.sound hadj.symm.reachable).trans huc⟩
          · intro hvu
            have hvC : v ∈ C := hW_eq s ▸ hvu.2.1
            have hadj : G.Adj ⟨v, hvC⟩ ⟨u, huC⟩ := (hdig.2.2.2.2.2 s hs v u hvu).1
            exact Finset.mem_filter.mpr ⟨hvC, hvC, (SimpleGraph.ConnectedComponent.sound hadj.reachable).trans huc⟩
        have hfM : ∀ r : Fin k, f r ∈ M := by
          have hstep : ∀ n : ℕ, f ⟨(r0.val + n) % k, Nat.mod_lt _ (by omega)⟩ ∈ M := by
            intro n; induction n with
            | zero =>
              have hmod : r0.val % k = r0.val := Nat.mod_eq_of_lt r0.isLt
              simpa [hmod, hr0a] using he0M
            | succ n ih =>
              have h1 := hfarr ⟨(r0.val + n) % k, Nat.mod_lt _ (by omega)⟩
              rw [hsEq] at h1
              have hsucc : finSucc ⟨(r0.val + n) % k, Nat.mod_lt _ (by omega)⟩ =
                  ⟨(r0.val + (n + 1)) % k, Nat.mod_lt _ (by omega)⟩ := by
                ext; simp only [finSucc, Nat.mod_add_mod, Nat.add_assoc]
              rw [hsucc] at h1
              exact (hM_closed _ ih _).1 h1
          intro r
          have hr0lt : r0.val < k := r0.isLt
          have hsum : r0.val + (r.val + k - r0.val) = r.val + k := by omega
          have hmod : (r0.val + (r.val + k - r0.val)) % k = r.val := by
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
          have hfin : r = ⟨(r0.val + (r.val + k - r0.val)) % k, Nat.mod_lt _ (by omega)⟩ :=
            Fin.ext hmod.symm
          rw [hfin]
          exact hstep (r.val + k - r0.val)
        have hMC : M ⊆ C := by
          rcases Finset.mem_image.mp hM with ⟨c, _, rfl⟩; exact Finset.filter_subset _ _
        have hcard_ge : k ≤ TM s M := by
          let emb : Fin k → Pt d × Pt d × Pt d := fun r => (s, f r, f (finSucc r))
          have himg : Finset.univ.image emb ⊆ (TransFrom s).filter (fun e => e.2.1 ∈ M) := by
            intro e he
            rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
            have heS : emb r ∈ S := Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hs, Finset.mem_product.mpr ⟨hMC (hfM r), hMC (hfM (finSucc r))⟩⟩,
               ⟨k, f, hk_odd, hk_ge3, hfinj, fun r' => by dsimp only [emb]; rw [← hsEq]; exact hfarr r', r, rfl, rfl⟩⟩
            have hch := hno_unch_all_charge s hs M hM hg0 (emb r) heS rfl (hfM r)
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heS, rfl, hch⟩, hfM r⟩
          have hle := Finset.card_le_card himg
          rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => hfinj (congrArg (fun x => x.2.1) h)),
            Finset.card_univ, Fintype.card_fin] at hle
          exact hle
        split_ifs <;> omega
      · split_ifs <;> omega
    -- Global per-input surplus `Δ(t) = (UnchargedAt t).card + (TransFrom t).card - o` (always ≥ 0!):
    have hsum_gM : ∀ t ∈ F, ∑ M ∈ Comps, gM t M = (UnchargedAt t).card := by
      intro t _
      have hbi : UnchargedAt t = Comps.biUnion (fun M => (UnchargedAt t).filter (fun x => x ∈ M)) := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hx
          obtain ⟨M, hM, hxM⟩ := hComps_cover x (Finset.mem_filter.mp hx).1
          exact ⟨M, hM, hx, hxM⟩
        · rintro ⟨_, _, hx, _⟩; exact hx
      conv_rhs => rw [hbi]
      rw [Finset.card_biUnion]
      intro M₁ h1 M₂ h2 hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact Finset.disjoint_left.mp (hComps_disj M₁ h1 M₂ h2 hne)
        (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
    have hsum_TM : ∀ t ∈ F, ∑ M ∈ Comps, TM t M = (TransFrom t).card := by
      intro t _
      have hbi : TransFrom t = Comps.biUnion (fun M => (TransFrom t).filter (fun e => e.2.1 ∈ M)) := by
        ext e; simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro he
          have heC : e.2.1 ∈ C := (Finset.mem_product.mp (Finset.mem_product.mp
            (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2).1
          obtain ⟨M, hM, hxM⟩ := hComps_cover e.2.1 heC
          exact ⟨M, hM, he, hxM⟩
        · rintro ⟨_, _, he, _⟩; exact he
      conv_rhs => rw [hbi]
      rw [Finset.card_biUnion]
      intro M₁ h1 M₂ h2 hne; change Disjoint _ _; rw [Finset.disjoint_left]
      intro e he1 he2
      exact Finset.disjoint_left.mp (hComps_disj M₁ h1 M₂ h2 hne)
        (Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp he2).2
    have hΔ_ge : ∀ t ∈ F, o ≤ (UnchargedAt t).card + (TransFrom t).card := by
      intro t ht
      rw [← hOdd_sum, ← hsum_gM t ht, ← hsum_TM t ht, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun M hM => hcomp_nonneg t ht M hM
    -- Define `Δ(t) = (UnchargedAt t).card + (TransFrom t).card - o`:
    let Δ : Pt d → ℕ := fun t => (UnchargedAt t).card + (TransFrom t).card - o
    -- For every `t ∈ F ∩ Ω`, either `1 ≤ Δ t` OR `∃ s ∈ F, 1 ≤ Δ s ∧ ∃ e ∈ TransFrom s, RA.termS e = t ∧ e.2.2 = j0`:
    let M₀ : Finset (Pt d) := compOf (G.connectedComponentMk ⟨i0, hi0C⟩)
    have hM₀_mem : M₀ ∈ Comps := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hi0_M₀ : i0 ∈ M₀ := Finset.mem_filter.mpr ⟨hi0C, hi0C, rfl⟩
    have hj0_M₀ : j0 ∈ M₀ := Finset.mem_filter.mpr ⟨hj0C, hj0C,
      SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hij0).symm⟩
    have hpatch_blame : ∀ t ∈ F.filter (fun t => t ∈ Ω),
        1 ≤ Δ t ∨ ∃ s ∈ F, 1 ≤ Δ s ∧ ∃ e ∈ TransFrom s, RA.termS e = t ∧ e.2.2 = j0 := by
      intro t htΩ
      have htF : t ∈ F := (Finset.mem_filter.mp htΩ).1
      have htO : t ∈ Ω := (Finset.mem_filter.mp htΩ).2
      have hexcl := hExcl t htO
      -- Both `i0` and `j0` are path starts at `t` (by exclusivity `2a`):
      have hi0_start : isPathStart K ∅ C F t i0 := by
        refine ⟨(hW_eq t).symm ▸ hi0C, fun w hw => ?_⟩
        rcases hw with ⟨_, hwW, hiw, s, hsF, _, hEq⟩
        have hwC : w ∈ C := hW_eq t ▸ hwW
        refine hexcl.1 (Set.mem_add.mpr ⟨s, hF hsF, w, ?_, hEq.symm⟩)
        simp only [Finset.union_empty, Finset.mem_coe, Finset.mem_erase]
        exact ⟨hiw.symm, hwC⟩
      have hj0_start : isPathStart K ∅ C F t j0 := by
        refine ⟨(hW_eq t).symm ▸ hj0C, fun w hw => ?_⟩
        rcases hw with ⟨_, hwW, hjw, s, hsF, _, hEq⟩
        have hwC : w ∈ C := hW_eq t ▸ hwW
        refine hexcl.2 (Set.mem_add.mpr ⟨s, hF hsF, w, ?_, hEq.symm⟩)
        simp only [Finset.union_empty, Finset.mem_coe, Finset.mem_erase]
        exact ⟨hjw.symm, hwC⟩
      -- `i0` is UNCHARGED at `t` (by `2b-i` `hNoCharge_i0`)!
      have hi0_unch : i0 ∈ UnchargedAt t := by
        refine Finset.mem_filter.mpr ⟨hi0C, hi0_start, ?_⟩
        rintro ⟨e, heS, hts, h2v, he2⟩
        have htspec := RA.term_spec e heS
        have hsel := hS_sel e heS
        rcases hsel.2.2.1 with ⟨c, hcb, hca⟩
        have haC : e.2.1 ∈ C := (Finset.mem_product.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp heS).1).2).1
        have hcC : c ∈ C := hW_eq e.1 ▸ hca.2.1
        have hai : e.2.1 ≠ i0 := by rw [← he2]; exact h2v.1.2.2.1
        have hci : c ≠ i0 := by rw [← he2]; exact hcb
        have hca_ne : c ≠ e.2.1 := hca.2.2.1.symm
        rcases hca.2.2.2 with ⟨u, huF, _, hEq_u⟩
        have hs_eq : e.1 = t + (RA.termL e : ℝ) • (e.2.1 - i0) := by
          have h1 := htspec.2.2.1
          rw [hts, he2] at h1
          have h2 : e.1 = t - (RA.termL e : ℝ) • (i0 - e.2.1) := by rw [h1]; abel
          rw [h2, sub_eq_add_neg, ← smul_neg, neg_sub]
        have hu_eq : t + (RA.termL e : ℝ) • (e.2.1 - i0) + e.2.1 - c = u := by
          rw [← hs_eq, hEq_u]; abel
        exact hNoCharge_i0 t htO (RA.termL e) htspec.1 e.2.1 haC c hcC hai hci hca_ne (hu_eq.symm ▸ hF huF)
      by_cases hj0_ch : ∃ e ∈ S, RA.termS e = t ∧ isTwoVertexPath K ∅ C F t e.2.2 e.2.1 ∧ e.2.2 = j0
      · -- `j0` is charged by some `e ∈ S` at `s = e.1 ∈ F` -> `TM s M₀ ≥ 1` -> `Δ s ≥ 1`!
        right
        rcases hj0_ch with ⟨e, heS, hts, h2v, he2⟩
        have hsF : e.1 ∈ F := (Finset.mem_product.mp (Finset.mem_filter.mp heS).1).1
        have hch_e : isCharging e := by
          show isTwoVertexPath K ∅ C F (RA.termS e) e.2.2 e.2.1
          rw [hts]; exact h2v
        have heT : e ∈ TransFrom e.1 := Finset.mem_filter.mpr ⟨heS, rfl, hch_e⟩
        have he1_M₀ : e.2.1 ∈ M₀ := by
          have hadj0 := (hdig.2.2.2.2.2 t htF e.2.2 e.2.1 h2v.1).1
          rw [he2] at hadj0
          have hadj : G.Adj ⟨j0, hj0C⟩ ⟨e.2.1, hW_eq t ▸ h2v.1.1⟩ := hadj0
          have hj0c := (Finset.mem_filter.mp hj0_M₀).2.choose_spec
          exact Finset.mem_filter.mpr ⟨hW_eq t ▸ h2v.1.1, hW_eq t ▸ h2v.1.1,
            (SimpleGraph.ConnectedComponent.sound hadj.symm.reachable).trans hj0c⟩
        have hTM_pos : 1 ≤ TM e.1 M₀ := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heT, he1_M₀⟩⟩
        have hΔs : 1 ≤ Δ e.1 := by
          have h1 := hcomp_T_pos e.1 hsF M₀ hM₀_mem hTM_pos
          have hrest : ∑ M ∈ Comps.erase M₀, (if Odd M.card then 1 else 0) ≤
              ∑ M ∈ Comps.erase M₀, (gM e.1 M + TM e.1 M) :=
            Finset.sum_le_sum fun M hM => hcomp_nonneg e.1 hsF M (Finset.mem_of_mem_erase hM)
          have hsp1 : (if Odd M₀.card then 1 else 0) + ∑ M ∈ Comps.erase M₀, (if Odd M.card then 1 else 0) = o := by
            rw [Finset.add_sum_erase Comps (fun M => if Odd M.card then 1 else 0) hM₀_mem, hOdd_sum]
          have hsp2 : (gM e.1 M₀ + TM e.1 M₀) + ∑ M ∈ Comps.erase M₀, (gM e.1 M + TM e.1 M) =
              (UnchargedAt e.1).card + (TransFrom e.1).card := by
            rw [Finset.add_sum_erase Comps (fun M => gM e.1 M + TM e.1 M) hM₀_mem,
              Finset.sum_add_distrib, hsum_gM e.1 hsF, hsum_TM e.1 hsF]
          dsimp only [Δ]; omega
        exact ⟨e.1, hsF, hΔs, e, heT, hts, he2⟩
      · -- `j0` is ALSO uncharged at `t` -> `gM t M₀ ≥ 2` -> `Δ t ≥ 1`!
        left
        have hj0_unch : j0 ∈ UnchargedAt t := Finset.mem_filter.mpr ⟨hj0C, hj0_start, hj0_ch⟩
        have hg_ge2 : 2 ≤ gM t M₀ := by
          have hsub2 : ({i0, j0} : Finset (Pt d)) ⊆ (UnchargedAt t).filter (fun x => x ∈ M₀) := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_filter.mpr ⟨hi0_unch, hi0_M₀⟩
            · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨hj0_unch, hj0_M₀⟩
          have hle2 := Finset.card_le_card hsub2
          rw [Finset.card_pair hij0.1] at hle2
          exact hle2
        have hM₀_gain : (if Odd M₀.card then 1 else 0) + 1 ≤ gM t M₀ + TM t M₀ := by
          split_ifs <;> omega
        have hrest : ∑ M ∈ Comps.erase M₀, (if Odd M.card then 1 else 0) ≤
            ∑ M ∈ Comps.erase M₀, (gM t M + TM t M) :=
          Finset.sum_le_sum fun M hM => hcomp_nonneg t htF M (Finset.mem_of_mem_erase hM)
        have hsp1 : (if Odd M₀.card then 1 else 0) + ∑ M ∈ Comps.erase M₀, (if Odd M.card then 1 else 0) = o := by
          rw [Finset.add_sum_erase Comps (fun M => if Odd M.card then 1 else 0) hM₀_mem, hOdd_sum]
        have hsp2 : (gM t M₀ + TM t M₀) + ∑ M ∈ Comps.erase M₀, (gM t M + TM t M) =
            (UnchargedAt t).card + (TransFrom t).card := by
          rw [Finset.add_sum_erase Comps (fun M => gM t M + TM t M) hM₀_mem,
            Finset.sum_add_distrib, hsum_gM t htF, hsum_TM t htF]
        dsimp only [Δ]; omega
    -- Bound `(F ∩ Ω).card ≤ (C.card + 1) * ∑ s ∈ F, Δ s`:
    have hΩ_bound : (F.filter (fun t => t ∈ Ω)).card ≤ (C.card + 1) * ∑ s ∈ F, Δ s := by
      let Own := (F.filter (fun t => t ∈ Ω)).filter (fun t => 1 ≤ Δ t)
      let Blamed := (F.filter (fun t => t ∈ Ω)).filter (fun t => ¬ 1 ≤ Δ t)
      have hsplit_Ω : (F.filter (fun t => t ∈ Ω)).card = Own.card + Blamed.card :=
        (Finset.card_filter_add_card_filter_not (fun t => 1 ≤ Δ t)).symm
      have hOwn_le : Own.card ≤ ∑ s ∈ F, Δ s := by
        calc
          Own.card = ∑ _s ∈ Own, 1 := by simp
          _ ≤ ∑ s ∈ Own, Δ s := Finset.sum_le_sum fun s hs => (Finset.mem_filter.mp hs).2
          _ ≤ ∑ s ∈ F, Δ s := Finset.sum_le_sum_of_subset
            (Finset.filter_subset _ _ |>.trans (Finset.filter_subset _ _))
      -- Every `t ∈ Blamed` maps injectively to a charging arrow `e ∈ (F.filter (1 ≤ Δ ·)).biUnion TransFrom`:
      have hBlamed_le : Blamed.card ≤ C.card * ∑ s ∈ F, Δ s := by
        have hbl : ∀ t ∈ Blamed, ∃ e ∈ S, 1 ≤ Δ e.1 ∧ e.1 ∈ F ∧ isCharging e ∧ RA.termS e = t ∧ e.2.2 = j0 := by
          intro t htB
          rcases hpatch_blame t (Finset.mem_filter.mp htB).1 with h1 | ⟨s, hsF, hΔs, e, heT, hts, he2⟩
          · exact ((Finset.mem_filter.mp htB).2 h1).elim
          · rcases Finset.mem_filter.mp heT with ⟨heS, rfl, hch⟩
            exact ⟨e, heS, hΔs, hsF, hch, hts, he2⟩
        let fbl : Pt d → Pt d × Pt d × Pt d := fun t =>
          if h : t ∈ Blamed then Classical.choose (hbl t h) else (0, 0, 0)
        let PosF := F.filter (fun s => 1 ≤ Δ s)
        have hcard_le_bi : Blamed.card ≤ (PosF.biUnion TransFrom).card := by
          refine Finset.card_le_card_of_injOn fbl ?_ ?_
          · intro t htB
            have htB' : t ∈ Blamed := Finset.mem_coe.mp htB
            dsimp only [fbl]
            rw [dif_pos htB']
            rcases Classical.choose_spec (hbl t htB') with ⟨heS, hΔ, hsF, hch, _, _⟩
            refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨(Classical.choose (hbl t htB')).1,
              Finset.mem_filter.mpr ⟨hsF, hΔ⟩, ?_⟩)
            exact Finset.mem_filter.mpr ⟨heS, rfl, hch⟩
          · intro t₁ h1 t₂ h2 hEq
            have h1' : t₁ ∈ Blamed := Finset.mem_coe.mp h1
            have h2' : t₂ ∈ Blamed := Finset.mem_coe.mp h2
            dsimp only [fbl] at hEq
            rw [dif_pos h1', dif_pos h2'] at hEq
            have hts1 := (Classical.choose_spec (hbl t₁ h1')).2.2.2.2.1
            have hts2 := (Classical.choose_spec (hbl t₂ h2')).2.2.2.2.1
            rw [← hts1, ← hts2, hEq]
        have hTrans_le_C : ∀ s ∈ F, (TransFrom s).card ≤ C.card := by
          intro s hsF
          refine Finset.card_le_card_of_injOn (fun e : Pt d × Pt d × Pt d => e.2.1) ?_ ?_
          · intro e he
            exact (Finset.mem_product.mp (Finset.mem_product.mp
              (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2).1
          · intro e₁ h1 e₂ h2 hEq
            dsimp only at hEq
            have hs1 := (Finset.mem_filter.mp h1).2.1
            have hs2 := (Finset.mem_filter.mp h2).2.1
            have ha1 := (hS_sel e₁ (Finset.mem_filter.mp h1).1).2.1
            have ha2 := (hS_sel e₂ (Finset.mem_filter.mp h2).1).2.1
            rw [hs1] at ha1; rw [hs2, ← hEq] at ha2
            have hbEq := hdig.2.2.2.2.1 s hsF e₁.2.1 e₁.2.2 e₂.2.2 ha1 ha2
            exact Prod.ext (hs1.trans hs2.symm) (Prod.ext hEq hbEq)
        calc
          Blamed.card ≤ (PosF.biUnion TransFrom).card := hcard_le_bi
          _ ≤ ∑ s ∈ PosF, (TransFrom s).card := Finset.card_biUnion_le
          _ ≤ ∑ _s ∈ PosF, C.card := Finset.sum_le_sum fun s hs => hTrans_le_C s (Finset.mem_filter.mp hs).1
          _ = C.card * PosF.card := by simp [mul_comm]
          _ ≤ C.card * ∑ s ∈ F, Δ s := Nat.mul_le_mul_left C.card (by
              calc
                PosF.card = ∑ _s ∈ PosF, 1 := by simp
                _ ≤ ∑ s ∈ PosF, Δ s := Finset.sum_le_sum fun s hs => (Finset.mem_filter.mp hs).2
                _ ≤ ∑ s ∈ F, Δ s := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      nlinarith
    -- Assemble the final finite-sample inequality:
    have h2act := two_mul_activeOutputs_eq hd hK (Q := ∅) (by simp) hC (by simp) hTF hF
    have hAct_eq : activeOutputsGen K ∅ C F =
        (F + C).filter (fun x => x ∉ interior K + ((∅ : Finset (Pt d)) : Set (Pt d))) := by
      ext x
      simp only [activeOutputsGen, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        Finset.mem_add, hW_eq, Finset.coe_empty, Set.add_empty, Set.mem_empty_iff_false,
        not_false_eq_true, and_true, Prod.exists]
      constructor
      · rintro ⟨t, i, ⟨⟨ht, hi⟩, _⟩, rfl⟩; exact ⟨t, ht, i, hi, rfl⟩
      · rintro ⟨t, ht, i, hi, rfl⟩; exact ⟨t, i, ⟨⟨ht, hi⟩, hi⟩, rfl⟩
    rw [hAct_eq] at h2act
    have h2sum : 2 * ((F + C).filter (fun x => x ∉ interior K + ((∅ : Finset (Pt d)) : Set (Pt d)))).card =
        ∑ t ∈ F, (C.card + o + Δ t) := by
      rw [h2act]
      have h1 : ∑ t ∈ F, ((activeSet K ∅ C t).card + numDirectedPaths K ∅ C F t) =
          ∑ t ∈ F, C.card + ∑ t ∈ F, (UnchargedAt t).card + ∑ t ∈ F, (TransFrom t).card := by
        rw [Finset.sum_add_distrib, Finset.sum_congr rfl (fun t _ => by rw [hW_eq t]),
          Finset.sum_congr rfl hpath_split, Finset.sum_add_distrib, hcharge_sum, add_assoc]
      have h2 : ∑ t ∈ F, (C.card + o + Δ t) =
          ∑ t ∈ F, C.card + ∑ t ∈ F, (UnchargedAt t).card + ∑ t ∈ F, (TransFrom t).card := by
        have hstep : ∑ t ∈ F, (C.card + o + Δ t) =
            ∑ t ∈ F, (C.card + ((UnchargedAt t).card + (TransFrom t).card)) :=
          Finset.sum_congr rfl fun t ht => by
            dsimp only [Δ]; have := hΔ_ge t ht; omega
        rw [hstep]
        simp only [Finset.sum_add_distrib, add_assoc]
      exact h1.trans h2.symm
    have hsum_ψ : ∑ t ∈ F, ψ t =
        (((C.card : ℝ) + (o : ℝ)) / 2) * (F.card : ℝ) +
          c0 * ((F.filter (fun t => t ∈ Ω)).card : ℝ) := by
      simp only [ψ, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite, Finset.sum_const_zero, add_zero]
      ring
    have hΩ_R : ((F.filter (fun t => t ∈ Ω)).card : ℝ) ≤
        ((C.card : ℝ) + 1) * (∑ s ∈ F, (Δ s : ℝ)) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hΩ_bound
      push_cast at h
      exact h
    have h2sum_R : 2 * (((F + C).filter (fun x => x ∉ interior K + ((∅ : Finset (Pt d)) : Set (Pt d)))).card : ℝ) =
        ((C.card : ℝ) + (o : ℝ)) * (F.card : ℝ) + ∑ t ∈ F, (Δ t : ℝ) := by
      calc
        2 * (((F + C).filter (fun x => x ∉ interior K + ((∅ : Finset (Pt d)) : Set (Pt d)))).card : ℝ)
          = ((2 * ((F + C).filter (fun x => x ∉ interior K + ((∅ : Finset (Pt d)) : Set (Pt d)))).card : ℕ) : ℝ) := by
              push_cast; rfl
        _ = ((∑ t ∈ F, (C.card + o + Δ t) : ℕ) : ℝ) := by rw [h2sum]
        _ = ∑ t ∈ F, (((C.card : ℝ) + (o : ℝ)) + (Δ t : ℝ)) := by push_cast; rfl
        _ = ∑ _t ∈ F, ((C.card : ℝ) + (o : ℝ)) + ∑ t ∈ F, (Δ t : ℝ) := Finset.sum_add_distrib
        _ = ((C.card : ℝ) + (o : ℝ)) * (F.card : ℝ) + ∑ t ∈ F, (Δ t : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hc0_mul : c0 * ((F.filter (fun t => t ∈ Ω)).card : ℝ) ≤ (∑ s ∈ F, (Δ s : ℝ)) / 2 := by
      have hpos : (0 : ℝ) < 2 * ((C.card : ℝ) + 1) := by positivity
      dsimp only [c0]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hpos (by norm_num)]
      nlinarith
    nlinarith
  have hred := lemma_finite_reduction hd hK (Q := ∅) (by simp) hC (by simp) μ hμ ψ hψ_meas hψ_fin hfin
  have hint_ψ : (∫ t in interior K, ψ t ∂μ) =
      ((C.card : ℝ) + (o : ℝ)) / 2 + c0 * (μ Ω).toReal := by
    have h1 : IntegrableOn (fun _ : Pt d => ((C.card : ℝ) + (o : ℝ)) / 2) (interior K) μ :=
      integrableOn_const (by simp)
    have h2 : IntegrableOn (fun t : Pt d => if t ∈ Ω then c0 else 0) (interior K) μ := by
      have hI : Integrable (Set.indicator Ω (fun _ : Pt d => c0)) (μ.restrict (interior K)) :=
        (integrable_const c0).indicator hΩopen.measurableSet
      refine hI.congr (Filter.Eventually.of_forall fun t => ?_)
      simp [Set.indicator]
    change (∫ t in interior K, (((C.card : ℝ) + (o : ℝ)) / 2 + if t ∈ Ω then c0 else 0) ∂μ) = _
    rw [MeasureTheory.integral_add h1 h2, MeasureTheory.setIntegral_const, smul_eq_mul,
      Measure.real, hμ, ENNReal.toReal_one, one_mul]
    congr 1
    have hind : (fun t : Pt d => if t ∈ Ω then c0 else 0) = Ω.indicator (fun _ => c0) := by
      ext t; simp [Set.indicator]
    rw [hind, MeasureTheory.integral_indicator hΩopen.measurableSet, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_comm, Measure.real, Measure.restrict_apply hΩopen.measurableSet,
      Set.inter_eq_left.mpr hΩsub]
  have hμΩ_pos : 0 < (μ Ω).toReal :=
    ENNReal.toReal_pos (hSupp Ω hΩopen hΩsub hΩne).ne' (measure_ne_top μ Ω)
  have hle := hred.2
  rw [hint_ψ, Finset.empty_union, Finset.coe_empty, translateEnvelope_empty, sub_zero] at hle
  have hmR : (minLights K (C : Set (Pt d)) : ℝ) = ((C.card : ℝ) + (o : ℝ)) / 2 := by
    have : (2 : ℝ) * (minLights K (C : Set (Pt d)) : ℝ) = (C.card : ℝ) + (o : ℝ) := by
      exact_mod_cast hm_eq_o
    linarith
  nlinarith

end HadwigerCommonVertex.Integrated