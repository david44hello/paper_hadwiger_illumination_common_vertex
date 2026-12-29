-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerCommonVertex.SparseBarrier

/-!
# Section 4.1: Allowed-Edge Vertex Covers (Theorem 1.5)

Proves Theorem 1.5 (`\label{thm:vcover}`) of version 1 of the paper by reducing
`SatisfiesVcoverCriterion K q J` to `IsSparseBarrier K q J false B ∅` with `B.Nonempty`
(via the Gallai–Edmonds decomposition of `L_J - y` and the piece-assignment digraph on `B`),
then invoking Theorem 1.6 (`SparseBarrier.theorem_1_6_proof`).
-/

open MeasureTheory Set Finset
open scoped Pointwise ENNReal Classical

@[expose] public section

namespace HadwigerCommonVertex.VertexCover

open HadwigerCommonVertex.GallaiEdmonds
open HadwigerCommonVertex.SparseBarrier

variable {d : ℕ}

private lemma card_subtype_eq_ncard {α : Type*} [Fintype α] (s : Set α) :
    Fintype.card {x : α // x ∈ s} = s.ncard := by
  have h1 : Fintype.card {x : α // x ∈ s} = (Finset.univ.filter (fun x : α => x ∈ s)).card :=
    Fintype.card_subtype _
  rw [h1, ← Set.ncard_coe_finset]
  congr 1; ext x; simp

/-- Deleting edges from a finite graph cannot decrease the number of odd-order connected components. -/
private lemma oddComponentsCount_mono_le {V : Type*} [Fintype V]
    (F₁ F₂ : SimpleGraph V) (hle : ∀ u v : V, F₁.Adj u v → F₂.Adj u v) :
    oddComponentsCount F₂ ≤ oddComponentsCount F₁ := by
  let hom : F₁ →g F₂ := ⟨id, fun {u v} h => hle u v h⟩
  let mapC : F₁.ConnectedComponent → F₂.ConnectedComponent := SimpleGraph.ConnectedComponent.map hom
  have hex : ∀ c₂ : F₂.ConnectedComponent, Odd c₂.supp.ncard →
      ∃ c₁ : F₁.ConnectedComponent, mapC c₁ = c₂ ∧ Odd c₁.supp.ncard := by
    intro c₂ hc₂
    let pre : Finset F₁.ConnectedComponent := Finset.univ.filter (fun c₁ => mapC c₁ = c₂)
    have hsum : ∑ c₁ ∈ pre, c₁.supp.ncard = c₂.supp.ncard := by
      have hbi : (Finset.univ.filter (fun v : V => v ∈ c₂.supp)) =
          pre.biUnion (fun c₁ => Finset.univ.filter (fun v : V => v ∈ c₁.supp)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, pre]
        constructor
        · intro hv
          exact ⟨F₁.connectedComponentMk v, hv, rfl⟩
        · rintro ⟨c₁, rfl, hvc₁⟩
          exact congrArg mapC hvc₁
      have hcard_l : (Finset.univ.filter (fun v : V => v ∈ c₂.supp)).card = c₂.supp.ncard := by
        rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
      rw [← hcard_l, hbi]
      rw [Finset.card_biUnion (fun a _ b _ hne => by
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro v hva hvb
        exact hne ((Finset.mem_filter.mp hva).2.symm.trans (Finset.mem_filter.mp hvb).2))]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
    by_contra hall
    push Not at hall
    have heven : Even (∑ c₁ ∈ pre, c₁.supp.ncard) :=
      Finset.even_sum (fun c₁ => c₁.supp.ncard) fun c₁ hc₁ => hall c₁ (Finset.mem_filter.mp hc₁).2
    rw [hsum] at heven
    exact (Nat.not_even_iff_odd.mpr hc₂) heven
  let Odd₂ : Finset F₂.ConnectedComponent := Finset.univ.filter (fun c => Odd c.supp.ncard)
  let Odd₁ : Finset F₁.ConnectedComponent := Finset.univ.filter (fun c => Odd c.supp.ncard)
  have h1 : Odd₁.card = oddComponentsCount F₁ := by
    unfold oddComponentsCount; rw [← Set.ncard_coe_finset]; congr 1; ext c; simp [Odd₁]
  have h2 : Odd₂.card = oddComponentsCount F₂ := by
    unfold oddComponentsCount; rw [← Set.ncard_coe_finset]; congr 1; ext c; simp [Odd₂]
  rw [← h1, ← h2]
  by_cases hEmpty : Odd₂ = ∅
  · rw [hEmpty]; simp
  · obtain ⟨c₀, hc₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have hne₁ : Nonempty F₁.ConnectedComponent := ⟨(hex c₀ (Finset.mem_filter.mp hc₀).2).choose⟩
    let dummy : F₁.ConnectedComponent := Classical.choice hne₁
    let g : F₂.ConnectedComponent → F₁.ConnectedComponent := fun c₂ =>
      if h : Odd c₂.supp.ncard then (hex c₂ h).choose else dummy
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro c₂ hc₂
      have ho : Odd c₂.supp.ncard := (Finset.mem_filter.mp hc₂).2
      dsimp only [g]; rw [dif_pos ho]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hex c₂ ho).choose_spec.2⟩
    · intro a ha b hb heq
      have hoa : Odd a.supp.ncard := (Finset.mem_filter.mp ha).2
      have hob : Odd b.supp.ncard := (Finset.mem_filter.mp hb).2
      dsimp only [g] at heq
      rw [dif_pos hoa, dif_pos hob] at heq
      have hma := (hex a hoa).choose_spec.1
      have hmb := (hex b hob).choose_spec.1
      rw [← hma, ← hmb, heq]

/-- Any matching `M` in a finite graph `F` covers `2 * M.card` vertices. -/
private lemma card_saturated_eq_two_mul {V : Type*} [Fintype V]
    (F : SimpleGraph V) {M : Finset (Sym2 V)} (hM : IsGraphMatching F M) :
    (Finset.univ.filter (fun v : V => matchingSaturates M v)).card = 2 * M.card := by
  have hbi : Finset.univ.filter (fun v : V => matchingSaturates M v) =
      M.biUnion (fun e => Finset.univ.filter (fun v : V => v ∈ e)) := by
    ext v
    rw [Finset.mem_filter, Finset.mem_biUnion]
    simp [matchingSaturates]
  rw [hbi]
  rw [Finset.card_biUnion (fun e₁ he₁ e₂ he₂ hne => by
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hM.2 e₁ he₁ e₂ he₂ hne v (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2)]
  have h2 : ∀ e ∈ M, (Finset.univ.filter (fun v : V => v ∈ e)).card = 2 := by
    intro e he
    have hedge := hM.1 e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun h => F.loopless.irrefl a (h ▸ hedge)
      have hflt : Finset.univ.filter (fun v : V => v ∈ s(a, b)) = {a, b} := by
        ext v; simp [Sym2.mem_iff]
      rw [hflt, Finset.card_pair hab]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma two_mul_card_eq_of_perfect {V : Type*} [Fintype V]
    (F : SimpleGraph V) {M : Finset (Sym2 V)} (hM : IsPerfectGraphMatching F M) :
    2 * M.card = Fintype.card V := by
  have h := card_saturated_eq_two_mul F hM.1
  have hall : Finset.univ.filter (fun v : V => matchingSaturates M v) = Finset.univ := by
    ext v; simp [hM.2 v]
  rw [hall, Finset.card_univ] at h
  exact h.symm

private lemma two_mul_card_le_of_matching {V : Type*} [Fintype V]
    (F : SimpleGraph V) {M : Finset (Sym2 V)} (hM : IsGraphMatching F M) :
    2 * M.card ≤ Fintype.card V := by
  rw [← card_saturated_eq_two_mul F hM]
  exact Finset.card_le_univ _

/-- Sum of `c.supp.ncard` over all connected components equals `Fintype.card V`. -/
private lemma sum_comp_ncard_eq_card {V : Type*} [Fintype V] (F : SimpleGraph V) :
    ∑ c : F.ConnectedComponent, c.supp.ncard = Fintype.card V := by
  have hbi : (Finset.univ : Finset V) =
      (Finset.univ : Finset F.ConnectedComponent).biUnion
        (fun c => Finset.univ.filter (fun v : V => v ∈ c.supp)) := by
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
  rw [← Set.ncard_coe_finset]; congr 1; ext v; simp

private lemma card_subtype_ne {α : Type*} [Fintype α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype]
  have h : Finset.univ.filter (fun x : α => x ≠ a) = Finset.univ.erase a := by
    ext x; simp [ne_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

/-- Conditions (2) and (3) of `IsSparseBarrier` hold automatically for `X = ∅` on any
triangle-free simple graph `H`. -/
private lemma sparse_cond23_of_empty {E : Type*} {J : Finset E}
    (H : SimpleGraph J) (hTF : IsTriangleFree H) (B : Finset J) :
    (∀ (k : ℕ) (f : Fin k → J), IsOddCycleMap H k f → (∀ r, f r ∉ B) →
      5 ≤ (Finset.univ.filter (fun r : Fin k => f r ∉ (∅ : Finset J) ∧ f (finSucc r) ∉ (∅ : Finset J))).card) ∧
    (∀ (k : ℕ) (f : Fin k → J), IsOddCycleMap H k f → (∃ r, f r ∈ B) →
      3 ≤ (Finset.univ.filter (fun r : Fin k => sparseKeptCycleEdge B ∅ f r)).card) := by
  have hk5 : ∀ (k : ℕ) (f : Fin k → J), IsOddCycleMap H k f → 5 ≤ k := by
    intro k f ⟨hodd, h3, _, hadj⟩
    by_contra hlt
    have hk3 : k = 3 := by rcases hodd with ⟨m, hm⟩; omega
    subst hk3
    exact hTF (f 0) (f 1) (f 2) (hadj 0) (hadj 1) (hadj 2).symm
  refine ⟨?_, ?_⟩
  · intro k f hcyc _
    have : Finset.univ.filter (fun r : Fin k => f r ∉ (∅ : Finset J) ∧ f (finSucc r) ∉ (∅ : Finset J)) =
        Finset.univ := by ext r; simp
    rw [this, Finset.card_univ, Fintype.card_fin]
    exact hk5 k f hcyc
  · intro k f hcyc _
    have h5 := hk5 k f hcyc
    have hodd := hcyc.1
    have hsucc_pred : ∀ r : Fin k, finSucc (finPred r) = r := by
      intro r; ext; dsimp [finSucc, finPred]
      have hr := r.isLt
      by_cases h0 : r.val = 0
      · have hmod : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
        rw [h0, zero_add, hmod, show k - 1 + 1 = k by omega, Nat.mod_self]
      · have : (r.val + k - 1) % k = r.val - 1 := by
          rw [show r.val + k - 1 = (r.val - 1) + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this, show r.val - 1 + 1 = r.val by omega, Nat.mod_eq_of_lt hr]
    have hpred_succ : ∀ r : Fin k, finPred (finSucc r) = r := by
      intro r; ext; dsimp [finSucc, finPred]
      have hr := r.isLt
      by_cases hlast : r.val + 1 = k
      · have hk1 : k - 1 < k := by omega
        rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt hk1]; omega
      · have hmod : (r.val + 1) % k = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod, show r.val + 1 + k - 1 = r.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    have hsucc_inj : Function.Injective (@finSucc k) := Function.LeftInverse.injective hpred_succ
    have hpred_inj : Function.Injective (@finPred k) := Function.LeftInverse.injective hsucc_pred
    let S1 : Finset (Fin k) := Finset.univ.filter (fun r =>
      f r ∈ B ∧ f (finSucc r) ∉ B ∧ f (finSucc (finSucc r)) ∉ B)
    let S2 : Finset (Fin k) := Finset.univ.filter (fun r =>
      f (finSucc r) ∈ B ∧ f r ∉ B ∧ f (finPred r) ∉ B)
    have h3S1 : 3 * S1.card ≤ k := by
      let A0 := S1
      let A1 := S1.image finSucc
      let A2 := S1.image (fun r => finSucc (finSucc r))
      have hd01 : Disjoint A0 A1 := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        rcases Finset.mem_image.mp hx1 with ⟨r, hr, rfl⟩
        exact (Finset.mem_filter.mp hr).2.2.1 (Finset.mem_filter.mp hx0).2.1
      have hd02 : Disjoint A0 A2 := by
        rw [Finset.disjoint_left]
        intro x hx0 hx2
        rcases Finset.mem_image.mp hx2 with ⟨r, hr, rfl⟩
        exact (Finset.mem_filter.mp hr).2.2.2 (Finset.mem_filter.mp hx0).2.1
      have hd12 : Disjoint A1 A2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨r₁, hr₁, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨r₂, hr₂, heq⟩
        have hreq : r₁ = finSucc r₂ := hsucc_inj heq.symm
        have h1 : f r₁ ∈ B := (Finset.mem_filter.mp hr₁).2.1
        rw [hreq] at h1
        exact (Finset.mem_filter.mp hr₂).2.2.1 h1
      have hcard_u : (A0 ∪ A1 ∪ A2).card = 3 * S1.card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
          Finset.card_union_of_disjoint hd01,
          Finset.card_image_of_injective _ hsucc_inj,
          Finset.card_image_of_injective _ (fun a b h => hsucc_inj (hsucc_inj h))]
        ring
      have hle : (A0 ∪ A1 ∪ A2).card ≤ k := by
        simpa using Finset.card_le_univ (A0 ∪ A1 ∪ A2)
      omega
    have h3S2 : 3 * S2.card ≤ k := by
      let B0 := S2.image finSucc
      let B1 := S2
      let B2 := S2.image finPred
      have hd01 : Disjoint B0 B1 := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        rcases Finset.mem_image.mp hx0 with ⟨r, hr, rfl⟩
        exact (Finset.mem_filter.mp hx1).2.2.1 (Finset.mem_filter.mp hr).2.1
      have hd02 : Disjoint B0 B2 := by
        rw [Finset.disjoint_left]
        intro x hx0 hx2
        rcases Finset.mem_image.mp hx0 with ⟨r₁, hr₁, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨r₂, hr₂, heq⟩
        have hreq : finSucc r₁ = finPred r₂ := heq.symm
        have h1 : f (finSucc r₁) ∈ B := (Finset.mem_filter.mp hr₁).2.1
        rw [hreq] at h1
        exact (Finset.mem_filter.mp hr₂).2.2.2 h1
      have hd12 : Disjoint B1 B2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨r, hr, rfl⟩
        have h1 : f (finSucc (finPred r)) ∈ B := (Finset.mem_filter.mp hx1).2.1
        rw [hsucc_pred] at h1
        exact (Finset.mem_filter.mp hr).2.2.1 h1
      have hcard_u : (B0 ∪ B1 ∪ B2).card = 3 * S2.card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
          Finset.card_union_of_disjoint hd01,
          Finset.card_image_of_injective _ hsucc_inj,
          Finset.card_image_of_injective _ hpred_inj]
        ring
      have hle : (B0 ∪ B1 ∪ B2).card ≤ k := by
        simpa using Finset.card_le_univ (B0 ∪ B1 ∪ B2)
      omega
    have hbad_sub : Finset.univ.filter (fun r : Fin k => ¬ sparseKeptCycleEdge B ∅ f r) ⊆ S1 ∪ S2 := by
      intro r hr
      have hns := (Finset.mem_filter.mp hr).2
      unfold sparseKeptCycleEdge at hns
      simp only [Finset.notMem_empty, not_false_eq_true, true_and, not_and, not_not] at hns
      by_cases h1 : f r ∈ B ∧ f (finSucc r) ∉ B ∧ f (finSucc (finSucc r)) ∉ B
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        tauto
    have hbad_le : (Finset.univ.filter (fun r : Fin k => ¬ sparseKeptCycleEdge B ∅ f r)).card ≤
        S1.card + S2.card :=
      (Finset.card_le_card hbad_sub).trans (Finset.card_union_le S1 S2)
    have hsum : (Finset.univ.filter (fun r : Fin k => sparseKeptCycleEdge B ∅ f r)).card +
        (Finset.univ.filter (fun r : Fin k => ¬ sparseKeptCycleEdge B ∅ f r)).card = k := by
      have hdisj : Disjoint (Finset.univ.filter (fun r : Fin k => sparseKeptCycleEdge B ∅ f r))
          (Finset.univ.filter (fun r : Fin k => ¬ sparseKeptCycleEdge B ∅ f r)) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : Finset.univ.filter (fun r : Fin k => sparseKeptCycleEdge B ∅ f r) ∪
          Finset.univ.filter (fun r : Fin k => ¬ sparseKeptCycleEdge B ∅ f r) = Finset.univ := by
        ext r; simp [em]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    rcases hodd with ⟨m, hm⟩
    have hm_split : m = 2 ∨ 3 ≤ m := by omega
    rcases hm_split with rfl | hm3 <;> omega

/-- Any nonempty finite simple graph with a perfect matching has at least one odd component after
deleting any single vertex `v`. -/
private lemma one_le_odd_erase_of_perfect {V : Type*} [Fintype V]
    (F : SimpleGraph V) (hPM : HasPerfectMatching F) (v : V) :
    1 ≤ oddComponentsCount (F.induce {w : V | w ≠ v}) := by
  rcases hPM with ⟨M, hM⟩
  have h2 := two_mul_card_eq_of_perfect F hM
  let F' := F.induce {w : V | w ≠ v}
  have hcard : Fintype.card {w : V // w ≠ v} = Fintype.card V - 1 :=
    card_subtype_ne v
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hodd : Odd (Fintype.card {w : V // w ≠ v}) := by
    rw [hcard]; refine ⟨M.card - 1, ?_⟩; omega
  have hsum := sum_comp_ncard_eq_card F'
  have hex : ∃ c : F'.ConnectedComponent, Odd c.supp.ncard := by
    by_contra hall
    push Not at hall
    have hev : Even (∑ c : F'.ConnectedComponent, c.supp.ncard) :=
      Finset.even_sum (fun c => c.supp.ncard) fun c _ => hall c
    rw [hsum] at hev
    exact (Nat.not_even_iff_odd.mpr hodd) hev
  rcases hex with ⟨c, hc⟩
  unfold oddComponentsCount
  have hne : ({c : F'.ConnectedComponent | Odd c.supp.ncard}).Nonempty := ⟨c, hc⟩
  exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr hne)

set_option maxHeartbeats 800000 in
/-- **Core reduction of Section 4.1:** In Case (2) of Theorem 1.4, any allowed-edge vertex cover
`SatisfiesVcoverCriterion K q J` produces a nonempty barrier `B : Finset J` with `X = ∅`
satisfying `IsSparseBarrier K q J false B ∅` (using `H[J]` alone). -/
theorem vcover_imp_sparse_barrier (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hCase2 : IsCase2Component K C q J)
    (hVC : SatisfiesVcoverCriterion K q J) :
    ∃ B : Finset J, IsSparseBarrier K q J false B ∅ ∧ B.Nonempty := by
  rcases hCase2 with ⟨hC, hq, hqC, hTF, hNoE, hmNe, hPM_HR, hJcomp⟩
  let R := geRemainderFinset K C
  let HR := unblockedGraph K {q} R
  let H := unblockedGraph K {q} J
  let L := supportedUnblockedGraph K q J
  have hRC : R ⊆ C := fun x hx => by simp only [R, geRemainderFinset, Finset.mem_filter] at hx; exact hx.1
  rcases hJcomp with ⟨cJ, hcJ⟩
  have hJR : J ⊆ R := fun x hx => ((hcJ x).mp hx).1
  have hJC : J ⊆ C := hJR.trans hRC
  have hTF_H : IsTriangleFree H := fun a b c hab hbc hac =>
    hTF ⟨a.1, hJC a.2⟩ ⟨b.1, hJC b.2⟩ ⟨c.1, hJC c.2⟩ hab.1 hbc.1 hac.1
  have hH_le_L : ∀ u v : J, H.Adj u v → L.Adj u v := fun _ _ h => Or.inl ⟨h.1, by simpa using h.2⟩
  -- Step 1: Restrict `MR` (perfect matching of `HR`) to `J` and `R \ J`.
  rcases hPM_HR with ⟨MR, hMR⟩
  have hMR_same_comp : ∀ u v : R, s(u, v) ∈ MR → HR.connectedComponentMk u = HR.connectedComponentMk v :=
    fun u v huv => SimpleGraph.ConnectedComponent.sound (hMR.1.1 s(u, v) huv).reachable
  have hPM_HJ : HasPerfectMatching H := by
    let emb : J → R := fun x => ⟨x.1, hJR x.2⟩
    have hemb_inj : Function.Injective emb := fun a b h => Subtype.ext (congrArg (fun x : R => x.1) h)
    let MJ : Finset (Sym2 J) := Finset.univ.filter (fun e => e.map emb ∈ MR)
    refine ⟨MJ, ⟨?_, ?_⟩, ?_⟩
    · intro e he
      have hedge := hMR.1.1 _ (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with | _ a b => exact hedge
    · intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
      have hne' : e₁.map emb ≠ e₂.map emb := fun h => hne (Sym2.map.injective hemb_inj h)
      exact hMR.1.2 _ (Finset.mem_filter.mp he₁).2 _ (Finset.mem_filter.mp he₂).2 hne' (emb v)
        (Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩) (Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩)
    · intro u
      rcases hMR.2 (emb u) with ⟨e, heMR, hu_in⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hcomp_eq := hMR_same_comp a b heMR
        have hu_comp : HR.connectedComponentMk (emb u) = cJ := ((hcJ u.1).mp u.2).2
        have haJ : a.1 ∈ J := by
          refine (hcJ a.1).mpr ⟨a.2, ?_⟩
          rcases Sym2.mem_iff.mp hu_in with h | h
          · rw [← h]; exact hu_comp
          · exact hcomp_eq.trans (h ▸ hu_comp)
        have hbJ : b.1 ∈ J := by
          refine (hcJ b.1).mpr ⟨b.2, ?_⟩
          rcases Sym2.mem_iff.mp hu_in with h | h
          · exact hcomp_eq.symm.trans (h ▸ hu_comp)
          · rw [← h]; exact hu_comp
        refine ⟨s(⟨a.1, haJ⟩, ⟨b.1, hbJ⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · exact heMR
        · rcases Sym2.mem_iff.mp hu_in with h | h
          · exact Sym2.mem_iff.mpr (Or.inl (Subtype.ext (congrArg (fun x : R => x.1) h)))
          · exact Sym2.mem_iff.mpr (Or.inr (Subtype.ext (congrArg (fun x : R => x.1) h)))
  have hPM_Rest : HasPerfectMatching (unblockedGraph K {q} (R \ J)) := by
    let emb : (R \ J : Finset (Fin d → ℝ)) → R := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩
    have hemb_inj : Function.Injective emb := fun a b h => Subtype.ext (congrArg (fun x : R => x.1) h)
    let Mrest : Finset (Sym2 (R \ J : Finset (Fin d → ℝ))) := Finset.univ.filter (fun e => e.map emb ∈ MR)
    refine ⟨Mrest, ⟨?_, ?_⟩, ?_⟩
    · intro e he
      have hedge := hMR.1.1 _ (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with | _ a b => exact hedge
    · intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
      have hne' : e₁.map emb ≠ e₂.map emb := fun h => hne (Sym2.map.injective hemb_inj h)
      exact hMR.1.2 _ (Finset.mem_filter.mp he₁).2 _ (Finset.mem_filter.mp he₂).2 hne' (emb v)
        (Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩) (Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩)
    · intro u
      rcases hMR.2 (emb u) with ⟨e, heMR, hu_in⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hcomp_eq := hMR_same_comp a b heMR
        have hu_not_cJ : HR.connectedComponentMk (emb u) ≠ cJ := fun h =>
          (Finset.mem_sdiff.mp u.2).2 ((hcJ u.1).mpr ⟨(Finset.mem_sdiff.mp u.2).1, h⟩)
        have haRJ : a.1 ∈ R \ J := by
          refine Finset.mem_sdiff.mpr ⟨a.2, fun haJ => ?_⟩
          have ha_cJ : HR.connectedComponentMk a = cJ := ((hcJ a.1).mp haJ).2
          rcases Sym2.mem_iff.mp hu_in with h | h
          · exact hu_not_cJ (h ▸ ha_cJ)
          · exact hu_not_cJ (h ▸ hcomp_eq.symm.trans ha_cJ)
        have hbRJ : b.1 ∈ R \ J := by
          refine Finset.mem_sdiff.mpr ⟨b.2, fun hbJ => ?_⟩
          have hb_cJ : HR.connectedComponentMk b = cJ := ((hcJ b.1).mp hbJ).2
          rcases Sym2.mem_iff.mp hu_in with h | h
          · exact hu_not_cJ (h ▸ hcomp_eq.trans hb_cJ)
          · exact hu_not_cJ (h ▸ hb_cJ)
        refine ⟨s(⟨a.1, haRJ⟩, ⟨b.1, hbRJ⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · exact heMR
        · rcases Sym2.mem_iff.mp hu_in with h | h
          · exact Sym2.mem_iff.mpr (Or.inl (Subtype.ext (congrArg (fun x : R => x.1) h)))
          · exact Sym2.mem_iff.mpr (Or.inr (Subtype.ext (congrArg (fun x : R => x.1) h)))
  have hPM_L : HasPerfectMatching L := by
    rcases hPM_HJ with ⟨MJ, hMJ⟩
    refine ⟨MJ, ⟨fun e he => ?_, hMJ.1.2⟩, hMJ.2⟩
    have hedge := hMJ.1.1 e he
    induction e using Sym2.ind with | _ a b => exact hH_le_L a b hedge
  -- Step 2: No supported pair `{u, v}` in `J` is an allowed edge of `L`!
  have hno_allowed_supp : ∀ u v : J, IsSupportedPair K q u.1 v.1 → ¬ IsAllowedEdge L u v := by
    intro u v hsupp ⟨MJ, hMJ, huvMJ⟩
    have hex_light_pt : ∀ x ∈ frontier K, ∃ dir : Fin d → ℝ, Illuminates K dir x := by
      intro x hx
      obtain ⟨w, hw⟩ := hK.2.2
      have hne : w - x ≠ 0 := by
        intro h0
        have : w = x := sub_eq_zero.mp h0
        rw [HadwigerNoTriple.IsConvexBody.frontier_eq_sdiff hK] at hx
        exact hx.2 (this ▸ hw)
      exact ⟨w - x, hne, 1, one_pos, by simpa using hw⟩
    have hL_compat : ∀ a b : J, L.Adj a b → AreCompatible K a.1 b.1 := by
      intro a b hab
      rcases hab with ⟨h1, _⟩ | ⟨hne, dir, h1, h2, _⟩
      · exact h1
      · exact ⟨hne, dir, h1, h2⟩
    have hmatch_lights : ∀ {α : Type} [Fintype α] (ι : α → Fin d → ℝ) (F : SimpleGraph α)
        (_hcompat : ∀ a b, F.Adj a b → AreCompatible K (ι a) (ι b))
        (M : Finset (Sym2 α)), IsGraphMatching F M →
        ∃ U : Finset (Fin d → ℝ), U.card ≤ M.card ∧
          ∀ a : α, matchingSaturates M a → ∃ dir ∈ U, Illuminates K dir (ι a) := by
      intro α _ ι F hcompat M hM
      have hedge_dir : ∀ e ∈ M, ∃ dir : Fin d → ℝ, ∀ a : α, a ∈ e → Illuminates K dir (ι a) := by
        intro e he
        have hedge := hM.1 e he
        induction e using Sym2.ind with
        | _ a b =>
          rcases (hcompat a b hedge).2 with ⟨dir, hd1, hd2⟩
          refine ⟨dir, fun x hx => ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact hd1
          · exact hd2
      let pick : Sym2 α → Fin d → ℝ := fun e =>
        if h : e ∈ M then (hedge_dir e h).choose else 0
      refine ⟨M.image pick, Finset.card_image_le, fun a ⟨e, heM, hae⟩ => ?_⟩
      refine ⟨pick e, Finset.mem_image_of_mem pick heM, ?_⟩
      dsimp only [pick]; rw [dif_pos heM]
      exact (hedge_dir e heM).choose_spec a hae
    -- Light `J ∪ {q}` with `≤ MJ.card` lights:
    have hlight_Jq : ∃ UJ : Finset (Fin d → ℝ), UJ.card ≤ MJ.card ∧
        IlluminatesSet K UJ (insert q (J : Set (Fin d → ℝ))) := by
      let MJ' := MJ.erase s(u, v)
      have hMJ' : IsGraphMatching L MJ' :=
        ⟨fun e he => hMJ.1.1 e (Finset.mem_of_mem_erase he),
         fun e₁ he₁ e₂ he₂ hne => hMJ.1.2 e₁ (Finset.mem_of_mem_erase he₁) e₂ (Finset.mem_of_mem_erase he₂) hne⟩
      obtain ⟨U1, hU1_card, hU1_lit⟩ := hmatch_lights Subtype.val L hL_compat MJ' hMJ'
      rcases hsupp.2 with ⟨dir0, hdu, hdv, hdq⟩
      refine ⟨insert dir0 U1, ?_, ?_⟩
      · have hcard_er : MJ'.card + 1 = MJ.card := Finset.card_erase_add_one huvMJ
        calc (insert dir0 U1).card ≤ U1.card + 1 := Finset.card_insert_le _ _
          _ ≤ MJ'.card + 1 := Nat.add_le_add_right hU1_card 1
          _ = MJ.card := hcard_er
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hxJ
        · exact ⟨dir0, Finset.mem_insert_self _ _, hdq⟩
        · let xJ : J := ⟨x, Finset.mem_coe.mp hxJ⟩
          by_cases hxu : xJ = u
          · subst hxu; exact ⟨dir0, Finset.mem_insert_self _ _, hdu⟩
          · by_cases hxv : xJ = v
            · subst hxv; exact ⟨dir0, Finset.mem_insert_self _ _, hdv⟩
            · rcases hMJ.2 xJ with ⟨e, heMJ, hxe⟩
              have he_ne : e ≠ s(u, v) := by
                intro heq; rw [heq, Sym2.mem_iff] at hxe
                rcases hxe with h | h; exact hxu h; exact hxv h
              rcases hU1_lit xJ ⟨e, Finset.mem_erase.mpr ⟨he_ne, heMJ⟩, hxe⟩ with ⟨dir, hdir, hlit⟩
              exact ⟨dir, Finset.mem_insert_of_mem hdir, hlit⟩
    rcases hlight_Jq with ⟨UJ, hUJ_card, hUJ_lit⟩
    rcases hPM_Rest with ⟨MRest, hMRest⟩
    obtain ⟨URest, hURest_card, hURest_lit⟩ := hmatch_lights Subtype.val (unblockedGraph K {q} (R \ J))
      (fun (_ _ : (R \ J : Finset (Fin d → ℝ))) (h : (unblockedGraph K {q} (R \ J)).Adj _ _) => h.1) MRest hMRest.1
    let G := compatGraph K C
    have hGE := gallai_edmonds_structure G
    rcases hGE with ⟨hpart, hdisj, _, hcomp_fc, _, ⟨σ, hσ_inj, hσ_adj⟩, htb_eq⟩
    let Eset := geExposable G
    let Aset := geNeighbors G
    let Rset := geRemainder G
    have hlight_comp : ∀ c : (G.induce Eset).ConnectedComponent,
        ∃ Uc : Finset (Fin d → ℝ), 2 * Uc.card ≤ c.supp.ncard + 1 ∧
          (∀ e : {x : C // x ∈ Eset}, e ∈ c.supp → ∃ dir ∈ Uc, Illuminates K dir e.1.1) ∧
          (∀ a : {x : C // x ∈ Aset}, σ a = c → ∃ dir ∈ Uc, Illuminates K dir a.1.1) := by
      intro c
      have ⟨hodd_c, hfc_c⟩ := hcomp_fc c
      have hcard_er : ∀ (e0 : {w : {x : C // x ∈ Eset} // w ∈ c.supp}),
          Fintype.card {x : {w : {x : C // x ∈ Eset} // w ∈ c.supp} // x ≠ e0} = c.supp.ncard - 1 := by
        intro e0
        have h1 : Fintype.card {x : {w : {x : C // x ∈ Eset} // w ∈ c.supp} // x ≠ e0} =
            Fintype.card {w : {x : C // x ∈ Eset} // w ∈ c.supp} - 1 := by
          convert card_subtype_ne e0
        rw [h1, card_subtype_eq_ncard]
      have hpos_c : 1 ≤ c.supp.ncard := by rcases hodd_c with ⟨m, hm⟩; omega
      by_cases hhit : ∃ a : {x : C // x ∈ Aset}, σ a = c
      · rcases hhit with ⟨a, rfl⟩
        rcases hσ_adj a with ⟨e0, he0_supp, hae0⟩
        rcases hfc_c ⟨e0, he0_supp⟩ with ⟨Mc, hMc⟩
        let ι : {x : {w : {x : C // x ∈ Eset} // w ∈ (σ a).supp} // x ≠ ⟨e0, he0_supp⟩} → Fin d → ℝ :=
          fun x => x.1.1.1.1
        obtain ⟨U1, hU1_card, hU1_lit⟩ := hmatch_lights ι _ (fun _ _ h => h) Mc hMc.1
        rcases hae0.2 with ⟨dir0, hda, hde0⟩
        refine ⟨insert dir0 U1, ?_, ?_, ?_⟩
        · have h2Mc := two_mul_card_eq_of_perfect _ hMc
          have hce : Fintype.card ↑{x : {w : {x : C // x ∈ Eset} // w ∈ (σ a).supp} | x ≠ ⟨e0, he0_supp⟩} =
              (σ a).supp.ncard - 1 := by
            convert hcard_er ⟨e0, he0_supp⟩
          rw [hce] at h2Mc
          have h1 : (insert dir0 U1).card ≤ U1.card + 1 := Finset.card_insert_le _ _
          omega
        · intro e he
          by_cases hee0 : e = e0
          · subst hee0; exact ⟨dir0, Finset.mem_insert_self _ _, hde0⟩
          · let x : {x : {w : {x : C // x ∈ Eset} // w ∈ (σ a).supp} // x ≠ ⟨e0, he0_supp⟩} :=
              ⟨⟨e, he⟩, fun h => hee0 (congrArg Subtype.val h)⟩
            rcases hU1_lit x (hMc.2 x) with ⟨dir, hdir, hlit⟩
            exact ⟨dir, Finset.mem_insert_of_mem hdir, hlit⟩
        · intro a' ha'
          have : a' = a := hσ_inj ha'
          subst this; exact ⟨dir0, Finset.mem_insert_self _ _, hda⟩
      · obtain ⟨e0, he0_supp⟩ := c.nonempty_supp
        rcases hfc_c ⟨e0, he0_supp⟩ with ⟨Mc, hMc⟩
        let ι : {x : {w : {x : C // x ∈ Eset} // w ∈ c.supp} // x ≠ ⟨e0, he0_supp⟩} → Fin d → ℝ :=
          fun x => x.1.1.1.1
        obtain ⟨U1, hU1_card, hU1_lit⟩ := hmatch_lights ι _ (fun _ _ h => h) Mc hMc.1
        obtain ⟨dir0, hde0⟩ := hex_light_pt e0.1.1 (hC e0.1.2)
        refine ⟨insert dir0 U1, ?_, ?_, ?_⟩
        · have h2Mc := two_mul_card_eq_of_perfect _ hMc
          have hce : Fintype.card ↑{x : {w : {x : C // x ∈ Eset} // w ∈ c.supp} | x ≠ ⟨e0, he0_supp⟩} =
              c.supp.ncard - 1 := by
            convert hcard_er ⟨e0, he0_supp⟩
          rw [hce] at h2Mc
          have h1 : (insert dir0 U1).card ≤ U1.card + 1 := Finset.card_insert_le _ _
          omega
        · intro e he
          by_cases hee0 : e = e0
          · subst hee0; exact ⟨dir0, Finset.mem_insert_self _ _, hde0⟩
          · let x : {x : {w : {x : C // x ∈ Eset} // w ∈ c.supp} // x ≠ ⟨e0, he0_supp⟩} :=
              ⟨⟨e, he⟩, fun h => hee0 (congrArg Subtype.val h)⟩
            rcases hU1_lit x (hMc.2 x) with ⟨dir, hdir, hlit⟩
            exact ⟨dir, Finset.mem_insert_of_mem hdir, hlit⟩
        · intro a' ha'; exact (hhit ⟨a', ha'⟩).elim
    choose Uc hUc_card hUc_E hUc_A using hlight_comp
    let UEA : Finset (Fin d → ℝ) := Finset.univ.biUnion Uc
    let Uall : Finset (Fin d → ℝ) := UJ ∪ URest ∪ UEA
    have hUall_lit : IlluminatesSet K Uall ((insert q C : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
      intro x hx
      rw [Finset.coe_insert] at hx
      rcases Set.mem_insert_iff.mp hx with hx_eq | hxC
      · rw [hx_eq]
        rcases hUJ_lit q (Set.mem_insert q _) with ⟨dir, hdir, hlit⟩
        exact ⟨dir, Finset.mem_union_left _ (Finset.mem_union_left _ hdir), hlit⟩
      · have hxC' : x ∈ C := Finset.mem_coe.mp hxC
        rcases hpart ⟨x, hxC'⟩ with hxE | hxA | hxR
        · let c := (G.induce Eset).connectedComponentMk ⟨⟨x, hxC'⟩, hxE⟩
          rcases hUc_E c ⟨⟨x, hxC'⟩, hxE⟩ rfl with ⟨dir, hdir, hlit⟩
          exact ⟨dir, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hdir⟩), hlit⟩
        · let c := σ ⟨⟨x, hxC'⟩, hxA⟩
          rcases hUc_A c ⟨⟨x, hxC'⟩, hxA⟩ rfl with ⟨dir, hdir, hlit⟩
          exact ⟨dir, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hdir⟩), hlit⟩
        · have hxRfin : x ∈ R := by
            simp only [R, geRemainderFinset, Finset.mem_filter]
            exact ⟨hxC', hxC', hxR⟩
          by_cases hxJ : x ∈ J
          · rcases hUJ_lit x (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr hxJ)) with ⟨dir, hdir, hlit⟩
            exact ⟨dir, Finset.mem_union_left _ (Finset.mem_union_left _ hdir), hlit⟩
          · have hxRJ : x ∈ R \ J := Finset.mem_sdiff.mpr ⟨hxRfin, hxJ⟩
            rcases hURest_lit ⟨x, hxRJ⟩ (hMRest.2 ⟨x, hxRJ⟩) with ⟨dir, hdir, hlit⟩
            exact ⟨dir, Finset.mem_union_left _ (Finset.mem_union_right _ hdir), hlit⟩
    -- Compute `2 * Uall.card ≤ 2 * (C.card - maxMatchingSize G)`!
    have h2UEA : 2 * UEA.card ≤ Eset.ncard + oddComponentsCount (G.induce Eset) := by
      have hcard_le : UEA.card ≤ ∑ c : (G.induce Eset).ConnectedComponent, (Uc c).card :=
        Finset.card_biUnion_le
      have h2sum : 2 * ∑ c : (G.induce Eset).ConnectedComponent, (Uc c).card ≤
          ∑ c : (G.induce Eset).ConnectedComponent, (c.supp.ncard + 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun c _ => hUc_card c
      have hsum_split : ∑ c : (G.induce Eset).ConnectedComponent, (c.supp.ncard + 1) =
          Eset.ncard + oddComponentsCount (G.induce Eset) := by
        rw [Finset.sum_add_distrib, sum_comp_ncard_eq_card, card_subtype_eq_ncard,
          Finset.sum_const, smul_eq_mul, mul_one]
        congr 1
        unfold oddComponentsCount
        have hall_odd : {c : (G.induce Eset).ConnectedComponent | Odd c.supp.ncard} = Set.univ := by
          ext c; exact ⟨fun _ => trivial, fun _ => (hcomp_fc c).1⟩
        rw [hall_odd, Set.ncard_univ, Nat.card_eq_fintype_card, Finset.card_univ]
      omega
    have h2MJ := two_mul_card_eq_of_perfect L hMJ
    have h2MRest := two_mul_card_eq_of_perfect (unblockedGraph K {q} (R \ J)) hMRest
    rw [Fintype.card_coe] at h2MJ h2MRest
    have hR_split : (R \ J).card + J.card = R.card := Finset.card_sdiff_add_card_eq_card hJR
    have hR_ncard : R.card = Rset.ncard := by
      have h1 : R.card = (Finset.univ.filter (fun x : C => x ∈ Rset)).card := by
        refine Finset.card_bij (fun x hx => ⟨x, hRC hx⟩) ?_ ?_ ?_
        · intro x hx
          have hx' : x ∈ C ∧ ∃ h : x ∈ C, (⟨x, h⟩ : C) ∈ Rset := by
            simpa only [R, geRemainderFinset, Finset.mem_filter] using hx
          rcases hx'.2 with ⟨_, hrx⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrx⟩
        · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
        · intro v hv
          refine ⟨v.1, ?_, Subtype.ext rfl⟩
          simp only [R, geRemainderFinset, Finset.mem_filter]
          exact ⟨v.2, v.2, (Finset.mem_filter.mp hv).2⟩
      rw [h1, ← Set.ncard_coe_finset]; refine congrArg Set.ncard ?_; ext v; simp
    have hC_part : Eset.ncard + Aset.ncard + Rset.ncard = C.card := by
      have hEA : Disjoint Eset Aset := hdisj.1
      have hEAR : Disjoint (Eset ∪ Aset) Rset := Set.disjoint_union_left.mpr ⟨hdisj.2.1, hdisj.2.2⟩
      have hunion : Eset ∪ Aset ∪ Rset = Set.univ := by
        ext v; simp only [Set.mem_union, Set.mem_univ, iff_true]
        rcases hpart v with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      rw [← Set.ncard_union_eq hEA (Set.toFinite _) (Set.toFinite _),
        ← Set.ncard_union_eq hEAR (Set.toFinite _) (Set.toFinite _), hunion,
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
    have hUall_card : Uall.card ≤ C.card - maxMatchingSize G := by
      have hle_u : Uall.card ≤ UJ.card + URest.card + UEA.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      rw [Fintype.card_coe] at htb_eq
      change 2 * maxMatchingSize G + oddComponentsCount (G.induce Eset) = C.card + Aset.ncard at htb_eq
      have hmax_le : maxMatchingSize G ≤ C.card := by
        obtain ⟨Mmax, hMmax, hMcard⟩ := exists_isMaximumMatching G
        have := two_mul_card_le_of_matching G hMmax.1
        rw [Fintype.card_coe] at this; omega
      omega
    have hm_le : minLights K (insert q (C : Set (Fin d → ℝ))) ≤
        minLights K (C : Set (Fin d → ℝ)) := by
      rw [minLights_eq_card_sub_maxMatchingSize hd hK hC hTF]
      exact Nat.sInf_le ⟨Uall, hUall_card, by rwa [← Finset.coe_insert]⟩
    have hm_ge : minLights K (C : Set (Fin d → ℝ)) ≤
        minLights K (insert q (C : Set (Fin d → ℝ))) := by
      refine csInf_le_csInf (OrderBot.bddBelow _)
        ⟨Uall.card, Uall, le_rfl, by rwa [← Finset.coe_insert]⟩ ?_
      intro n ⟨U, hUcard, hUlit⟩
      exact ⟨U, hUcard, fun x hx => hUlit x (Set.mem_insert_of_mem _ hx)⟩
    apply hmNe
    have hset : ((insert q C : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) = insert q (C : Set (Fin d → ℝ)) := by
      ext x; simp
    convert le_antisymm hm_le hm_ge using 2
    ext x; simp
  -- Step 3: Gallai–Edmonds on `L - y` and the piece-assignment digraph on `B`!
  rcases hVC with ⟨y, hyVC⟩
  let Vy : Type := ↥({w : J | w ≠ y} : Set J)
  let Ly := L.induce {w : J | w ≠ y}
  have hGEy := gallai_edmonds_structure Ly
  rcases hGEy with ⟨hpy, hdy, hnoERy, hcomp_fcy, hPM_Ry, ⟨σy, hσy_inj, hσy_adj⟩, htby⟩
  let Ey := geExposable Ly
  let Ay := geNeighbors Ly
  let Ry := geRemainder Ly
  -- Show `2 * maxMatchingSize Ly = J.card - 2` and `odd(Ly[Ey]) = Ay.ncard + 1`:
  have hVy_card : Fintype.card Vy = J.card - 1 := by
    have h1 : Fintype.card Vy = Fintype.card J - 1 := by convert card_subtype_ne y
    rw [h1, Fintype.card_coe]
  have hJ_pos : 2 ≤ J.card := by
    rcases hPM_L with ⟨M0, hM0⟩
    have h2 := two_mul_card_eq_of_perfect L hM0
    rw [Fintype.card_coe] at h2
    have hy1 : 1 ≤ J.card := by
      have := Fintype.card_pos_iff.mpr ⟨y⟩
      rwa [Fintype.card_coe] at this
    omega
  -- Helper: from any perfect matching `M` of `L`, deleting `y`'s edge gives a maximum matching `M_y` of `Ly`!
  have hrestrict_My : ∀ (M : Finset (Sym2 J)), IsPerfectGraphMatching L M →
      ∃ (z : Vy) (My : Finset (Sym2 Vy)),
        s(y, z.1) ∈ M ∧
        IsMaximumMatching Ly My ∧
        (∀ a b : Vy, s(a, b) ∈ My ↔ s(a.1, b.1) ∈ M) ∧
        (∀ w : Vy, matchingSaturates My w ↔ w ≠ z) ∧
        2 * My.card = J.card - 2 := by
    intro M hM
    rcases hM.2 y with ⟨ey, heyM, hy_in⟩
    have hedge_y := hM.1.1 ey heyM
    have hex_z : ∃ z : J, z ≠ y ∧ ey = s(y, z) := by
      induction ey using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := fun h => L.loopless.irrefl a (h ▸ hedge_y)
        rcases Sym2.mem_iff.mp hy_in with rfl | rfl
        · exact ⟨b, hab.symm, rfl⟩
        · exact ⟨a, hab, Sym2.eq_swap⟩
    rcases hex_z with ⟨z, hzy, rfl⟩
    let My : Finset (Sym2 Vy) := Finset.univ.filter (fun e => e.map Subtype.val ∈ M)
    have hMy_iff : ∀ a b : Vy, s(a, b) ∈ My ↔ s(a.1, b.1) ∈ M := fun a b => by
      simp only [My, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    have hMy_match : IsGraphMatching Ly My := by
      refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne v hv₁ hv₂ => ?_⟩
      · have hm := hM.1.1 _ (Finset.mem_filter.mp he).2
        induction e using Sym2.ind with | _ a b => exact hm
      · have hne' : e₁.map Subtype.val ≠ e₂.map Subtype.val :=
          fun h => hne (Sym2.map.injective Subtype.val_injective h)
        exact hM.1.2 _ (Finset.mem_filter.mp he₁).2 _ (Finset.mem_filter.mp he₂).2 hne' v.1
          (Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩) (Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩)
    have hMy_sat : ∀ w : Vy, matchingSaturates My w ↔ w ≠ ⟨z, hzy⟩ := by
      intro w
      constructor
      · rintro ⟨e, heMy, hwe⟩ rfl
        have hmemM := (Finset.mem_filter.mp heMy).2
        have hne_ey : e.map Subtype.val ≠ s(y, z) := by
          intro heq
          have hy_in_e : y ∈ e.map Subtype.val := heq ▸ Sym2.mem_mk_left y z
          rcases Sym2.mem_map.mp hy_in_e with ⟨u, _, hu⟩
          exact u.2 hu
        exact hM.1.2 _ hmemM _ heyM hne_ey z (Sym2.mem_map.mpr ⟨⟨z, hzy⟩, hwe, rfl⟩) (Sym2.mem_mk_right y z)
      · intro hwz
        rcases hM.2 w.1 with ⟨e, heM, hwe⟩
        have he_ne : e ≠ s(y, z) := by
          intro heq; rw [heq, Sym2.mem_iff] at hwe
          rcases hwe with h | h
          · exact w.2 h
          · exact hwz (Subtype.ext h)
        induction e using Sym2.ind with
        | _ a b =>
          have ha_ne : a ≠ y := fun h => by
            subst h; exact hM.1.2 _ heM _ heyM he_ne a (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
          have hb_ne : b ≠ y := fun h => by
            subst h; exact hM.1.2 _ heM _ heyM he_ne b (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
          refine ⟨s(⟨a, ha_ne⟩, ⟨b, hb_ne⟩), (hMy_iff _ _).mpr heM, ?_⟩
          rcases Sym2.mem_iff.mp hwe with h | h
          · exact Sym2.mem_iff.mpr (Or.inl (Subtype.ext h))
          · exact Sym2.mem_iff.mpr (Or.inr (Subtype.ext h))
    have h2My : 2 * My.card = J.card - 2 := by
      have hsat := card_saturated_eq_two_mul Ly hMy_match
      have hflt : Finset.univ.filter (fun w : Vy => matchingSaturates My w) =
          Finset.univ.erase ⟨z, hzy⟩ := by
        ext w; simp [hMy_sat w]
      rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hsat
      rw [hVy_card] at hsat
      omega
    have hMy_max : IsMaximumMatching Ly My := by
      refine ⟨hMy_match, fun M' hM' => ?_⟩
      have hle := two_mul_card_le_of_matching Ly hM'
      have hcard' : Fintype.card Vy = J.card - 1 := hVy_card
      rw [hcard'] at hle
      have h2M := two_mul_card_eq_of_perfect L hM
      rw [Fintype.card_coe] at h2M
      omega
    exact ⟨⟨z, hzy⟩, My, heyM, hMy_max, hMy_iff, hMy_sat, h2My⟩
  -- Deduce `2 * maxMatchingSize Ly = J.card - 2` and `odd(Ly[Ey]) = Ay.ncard + 1`!
  rcases hPM_L with ⟨M0, hM0⟩
  obtain ⟨z0, My0, hz0M0, hMy0_max, hMy0_iff, hMy0_sat, h2My0⟩ := hrestrict_My M0 hM0
  have hmaxLy : 2 * maxMatchingSize Ly = J.card - 2 := by
    obtain ⟨Mmax, hMmax, hcard⟩ := exists_isMaximumMatching Ly
    have h1 : Mmax.card ≤ My0.card := hMy0_max.2 Mmax hMmax.1
    have h2 : My0.card ≤ Mmax.card := hMmax.2 My0 hMy0_max.1
    omega
  have hoddEy : oddComponentsCount (Ly.induce Ey) = Ay.ncard + 1 := by
    have hcard' : Fintype.card Vy = J.card - 1 := hVy_card
    change 2 * maxMatchingSize Ly + oddComponentsCount (Ly.induce Ey) = Fintype.card Vy + Ay.ncard at htby
    omega
  -- Define `B := insert y (Ay lifted to J)`:
  let B : Finset J := insert y (Finset.univ.filter (fun w : J => ∃ hw : w ≠ y, (⟨w, hw⟩ : Vy) ∈ Ay))
  have hyB : y ∈ B := Finset.mem_insert_self _ _
  have hBne : B.Nonempty := ⟨y, hyB⟩
  have hB_card : B.card = Ay.ncard + 1 := by
    have hy_not : y ∉ Finset.univ.filter (fun w : J => ∃ hw : w ≠ y, (⟨w, hw⟩ : Vy) ∈ Ay) := by
      simp
    rw [Finset.card_insert_of_notMem hy_not]
    have hbij : (Finset.univ.filter (fun w : J => ∃ hw : w ≠ y, (⟨w, hw⟩ : Vy) ∈ Ay)).card =
        (Finset.univ.filter (fun w : Vy => w ∈ Ay)).card := by
      refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2.choose⟩) ?_ ?_ ?_
      · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.choose_spec⟩
      · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
      · intro w hw; exact ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, (Finset.mem_filter.mp hw).2⟩, Subtype.ext rfl⟩
    rw [hbij, ← Set.ncard_coe_finset]
    congr 1
    refine congrArg Set.ncard ?_
    ext w; simp
  -- Every `b ∈ B` is matched by any perfect matching `M` of `L` to a vertex of `Ey`, giving a
  -- bijection `pieceOf M : B → (Ly.induce Ey).ConnectedComponent`!
  let Pieces := (Ly.induce Ey).ConnectedComponent
  have hPieces_card : Fintype.card Pieces = B.card := by
    have hall_odd : {c : Pieces | Odd c.supp.ncard} = Set.univ := by
      ext c; exact ⟨fun _ => trivial, fun _ => (hcomp_fcy c).1⟩
    have h1 : oddComponentsCount (Ly.induce Ey) = Fintype.card Pieces := by
      unfold oddComponentsCount; rw [hall_odd, Set.ncard_univ, Nat.card_eq_fintype_card]
    omega
  -- Extract the piece assignment of ANY perfect matching `M` of `L`:
  have hpiece_assign : ∀ (M : Finset (Sym2 J)), IsPerfectGraphMatching L M →
      ∃ (π : B → Pieces) (partner : B → {w : Vy // w ∈ Ey}),
        Function.Bijective π ∧
        (∀ b : B, partner b ∈ (π b).supp ∧ s(b.1, (partner b).1.1) ∈ M) ∧
        (∀ r : Vy, r ∈ Ry → ∃ r' : Vy, r' ∈ Ry ∧ s(r.1, r'.1) ∈ M) := by
    intro M hM
    obtain ⟨z, My, hzM, hMy_max, hMy_iff, hMy_sat, _⟩ := hrestrict_My M hM
    have hmaxGE := maximum_matching_gallai_edmonds Ly hMy_max
    -- First `z ∈ Ey` because `My` leaves `z` unsaturated!
    have hzEy : z ∈ Ey := ⟨My, hMy_max, by simp [hMy_sat z]⟩
    -- For every `b : B`, find its partner in `Ey`:
    have hex_partner : ∀ b : B, ∃ e : {w : Vy // w ∈ Ey}, s(b.1, e.1.1) ∈ M := by
      intro b
      by_cases hby : b.1 = y
      · exact ⟨⟨z, hzEy⟩, hby.symm ▸ hzM⟩
      · have hbAy : (⟨b.1, hby⟩ : Vy) ∈ Ay := by
          have hb' := Finset.mem_insert.mp b.2
          rcases hb' with h | h
          · exact (hby h).elim
          · rcases (Finset.mem_filter.mp h).2 with ⟨_, hA⟩
            exact hA
        rcases hmaxGE.2.2.1 ⟨b.1, hby⟩ hbAy with ⟨e, heEy, heMy⟩
        exact ⟨⟨e, heEy⟩, (hMy_iff _ _).mp heMy⟩
    choose partner hpartner using hex_partner
    let π : B → Pieces := fun b => (Ly.induce Ey).connectedComponentMk (partner b)
    have hπ_inj : Function.Injective π := by
      intro b₁ b₂ heq
      -- Both `partner b₁` and `partner b₂` lie in the SAME component `c = π b₁`, and each is
      -- either unsaturated in `My` (if `b = y`) or matched to `Ay` in `My` (if `b ≠ y`)!
      -- By `hmaxGE.2.2.2`, there is a UNIQUE such vertex in `c.supp`!
      let c := π b₁
      let Sc : Finset {x : Vy // x ∈ Ey} := Finset.univ.filter (fun e : {x : Vy // x ∈ Ey} =>
          e ∈ c.supp ∧ (¬ matchingSaturates My e.1 ∨ ∃ a ∈ Ay, s(a, e.1) ∈ My))
      have hmem1 : partner b₁ ∈ Sc := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩
        by_cases h1 : b₁.1 = y
        · left
          have hpeq : (partner b₁).1 = z := by
            have hm1 : s(y, (partner b₁).1.1) ∈ M := by
              have := hpartner b₁; rwa [h1] at this
            have he_eq : s(y, (partner b₁).1.1) = s(y, z.1) := by
              by_contra hne
              exact hM.1.2 _ hm1 _ hzM hne y (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
            rcases Sym2.eq_iff.mp he_eq with ⟨_, h⟩ | ⟨h', _⟩
            · exact Subtype.ext h
            · exact (z.2 h'.symm).elim
          have : ¬ matchingSaturates My (partner b₁).1 := by
            rw [hpeq]; simp [hMy_sat z]
          exact this
        · right
          have hb1Ay : (⟨b₁.1, h1⟩ : Vy) ∈ Ay := by
            rcases Finset.mem_insert.mp b₁.2 with h | h
            · exact (h1 h).elim
            · exact (Finset.mem_filter.mp h).2.choose_spec
          exact ⟨⟨b₁.1, h1⟩, hb1Ay, (hMy_iff _ _).mpr (hpartner b₁)⟩
      have hmem2 : partner b₂ ∈ Sc := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm, ?_⟩
        by_cases h2 : b₂.1 = y
        · left
          have hpeq : (partner b₂).1 = z := by
            have hm2 : s(y, (partner b₂).1.1) ∈ M := by
              have := hpartner b₂; rwa [h2] at this
            have he_eq : s(y, (partner b₂).1.1) = s(y, z.1) := by
              by_contra hne
              exact hM.1.2 _ hm2 _ hzM hne y (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
            rcases Sym2.eq_iff.mp he_eq with ⟨_, h⟩ | ⟨h', _⟩
            · exact Subtype.ext h
            · exact (z.2 h'.symm).elim
          have : ¬ matchingSaturates My (partner b₂).1 := by
            rw [hpeq]; simp [hMy_sat z]
          exact this
        · right
          have hb2Ay : (⟨b₂.1, h2⟩ : Vy) ∈ Ay := by
            rcases Finset.mem_insert.mp b₂.2 with h | h
            · exact (h2 h).elim
            · exact (Finset.mem_filter.mp h).2.choose_spec
          exact ⟨⟨b₂.1, h2⟩, hb2Ay, (hMy_iff _ _).mpr (hpartner b₂)⟩
      have hSc_card : Sc.card = 1 := by
        convert hmaxGE.2.2.2 c
      rcases Finset.card_eq_one.mp hSc_card with ⟨e_u, he_u⟩
      have hp_eq : partner b₁ = partner b₂ := by
        rw [he_u] at hmem1 hmem2
        exact (Finset.mem_singleton.mp hmem1).trans (Finset.mem_singleton.mp hmem2).symm
      have he_eq : s(b₁.1, (partner b₁).1.1) = s(b₂.1, (partner b₁).1.1) := by
        by_contra hne
        exact hM.1.2 _ (hpartner b₁) _ (hp_eq ▸ hpartner b₂) hne (partner b₁).1.1
          (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
      rcases Sym2.eq_iff.mp he_eq with ⟨h, _⟩ | ⟨h1, _⟩
      · exact Subtype.ext h
      · exfalso
        have hself : L.Adj b₁.1 b₁.1 := by
          have := hM.1.1 _ (hpartner b₁)
          rwa [← h1] at this
        exact L.loopless.irrefl b₁.1 hself
    have hπ_bij : Function.Bijective π := by
      refine ⟨hπ_inj, ?_⟩
      exact (Fintype.bijective_iff_injective_and_card π).mpr
        ⟨hπ_inj, by rw [Fintype.card_coe, hPieces_card]⟩ |>.2
    refine ⟨π, partner, hπ_bij, fun b => ⟨rfl, hpartner b⟩, fun r hr => ?_⟩
    rcases hmaxGE.2.1 r hr with ⟨r', hr', hrr'⟩
    exact ⟨r', hr', (hMy_iff r r').mp hrr'⟩
  -- Fix `M0` and its piece bijection `π0 : B → Pieces`!
  obtain ⟨π0, partner0, hπ0_bij, hπ0_spec, hM0_Ry⟩ := hpiece_assign M0 hM0
  let π0_equiv : B ≃ Pieces := Equiv.ofBijective π0 hπ0_bij
  -- Digraph `Dadj` on `B`: `a → b` iff some vertex of `π0 a` is `L`-adjacent to `b`!
  let Dadj : B → B → Prop := fun a b =>
    ∃ e : {w : Vy // w ∈ Ey}, e ∈ (π0 a).supp ∧ L.Adj e.1.1 b.1
  -- Claim 1: Every `a : B` is reachable from `⟨y, hyB⟩` in `Dadj`!
  have hD_reach_from_y : ∀ a : B, Relation.ReflTransGen Dadj ⟨y, hyB⟩ a := by
    intro a
    obtain ⟨e0, he0_supp⟩ := (π0 a).nonempty_supp
    -- Since `e0.1 ∈ Ey = geExposable Ly`, pick a maximum matching `My` of `Ly` leaving `e0.1` unmatched!
    rcases e0.2 with ⟨My, hMy_max, he0_unsat⟩
    have hmaxGE := maximum_matching_gallai_edmonds Ly hMy_max
    -- Every `b : B` with `b.1 ≠ y` is matched in `My` to a vertex of `Ey`, whose piece is `f b ≠ π0 a`!
    have hex_f : ∀ b : B, ∀ hby : b.1 ≠ y, ∃ (e : {w : Vy // w ∈ Ey}), s(⟨b.1, hby⟩, e.1) ∈ My := by
      intro b hby
      have hbAy : (⟨b.1, hby⟩ : Vy) ∈ Ay := by
        rcases Finset.mem_insert.mp b.2 with h | h
        · exact (hby h).elim
        · exact (Finset.mem_filter.mp h).2.choose_spec
      rcases hmaxGE.2.2.1 ⟨b.1, hby⟩ hbAy with ⟨e, heEy, heMy⟩
      exact ⟨⟨e, heEy⟩, heMy⟩
    -- Define partial predecessor `prev : B → B` sending `b ≠ y` to `π0_equiv.symm (comp of My-partner of b)`,
    -- and `y` to `y`! Note `prev b → b` in `Dadj` for every `b ≠ y`, `prev b ≠ a` for every `b ≠ y`,
    -- and `prev` is injective on `B \ {y}`!
    let prev : B → B := fun b =>
      if h : b.1 ≠ y then
        π0_equiv.symm ((Ly.induce Ey).connectedComponentMk (hex_f b h).choose)
      else ⟨y, hyB⟩
    have hprev_edge : ∀ b : B, b.1 ≠ y → Dadj (prev b) b := by
      intro b hby
      let e := (hex_f b hby).choose
      have heMy : s(⟨b.1, hby⟩, e.1) ∈ My := (hex_f b hby).choose_spec
      have hadj : L.Adj e.1.1 b.1 := (hMy_max.1.1 _ heMy).symm
      refine ⟨e, ?_, hadj⟩
      have hpeq : π0 (prev b) = (Ly.induce Ey).connectedComponentMk e := by
        dsimp only [prev]; rw [dif_pos hby]
        exact π0_equiv.apply_symm_apply _
      rw [hpeq]; rfl
    have hprev_ne_a : ∀ b : B, b.1 ≠ y → prev b ≠ a := by
      intro b hby hEq
      have hcomp_eq : (Ly.induce Ey).connectedComponentMk (hex_f b hby).choose = π0 a := by
        have h := congrArg π0_equiv hEq
        dsimp only [prev] at h; rw [dif_pos hby] at h
        rwa [π0_equiv.apply_symm_apply] at h
      -- Both `e0` (unsaturated in `My`) and `(hex_f b hby).choose` (matched to `b ∈ Ay` in `My`)
      -- lie in `(π0 a).supp`, contradicting `hmaxGE.2.2.2 (π0 a)`!
      let e1 := (hex_f b hby).choose
      have he1_ne : e1 ≠ e0 := by
        intro h
        exact he0_unsat ⟨s(⟨b.1, hby⟩, e0.1), h ▸ (hex_f b hby).choose_spec, Sym2.mem_mk_right _ _⟩
      let Sa : Finset {x : Vy // x ∈ Ey} := Finset.univ.filter (fun e : {x : Vy // x ∈ Ey} =>
          e ∈ (π0 a).supp ∧ (¬ matchingSaturates My e.1 ∨ ∃ a' ∈ Ay, s(a', e.1) ∈ My))
      have h1 : e0 ∈ Sa :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he0_supp, Or.inl he0_unsat⟩
      have hbAy : (⟨b.1, hby⟩ : Vy) ∈ Ay := by
        rcases Finset.mem_insert.mp b.2 with h | h
        · exact (hby h).elim
        · exact (Finset.mem_filter.mp h).2.choose_spec
      have h2 : e1 ∈ Sa :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomp_eq, Or.inr ⟨⟨b.1, hby⟩, hbAy, (hex_f b hby).choose_spec⟩⟩
      have hSa_card : Sa.card = 1 := by convert hmaxGE.2.2.2 (π0 a)
      obtain ⟨eu, heu⟩ := Finset.card_eq_one.mp hSa_card
      rw [heu] at h1 h2
      exact he1_ne ((Finset.mem_singleton.mp h2).trans (Finset.mem_singleton.mp h1).symm)
    have hprev_inj : ∀ b₁ b₂ : B, b₁.1 ≠ y → b₂.1 ≠ y → prev b₁ = prev b₂ → b₁ = b₂ := by
      intro b₁ b₂ h1 h2 hEq
      have hcomp_eq : (Ly.induce Ey).connectedComponentMk (hex_f b₁ h1).choose =
          (Ly.induce Ey).connectedComponentMk (hex_f b₂ h2).choose := by
        have h := congrArg π0_equiv hEq
        dsimp only [prev] at h; rw [dif_pos h1, dif_pos h2] at h
        rwa [π0_equiv.apply_symm_apply, π0_equiv.apply_symm_apply] at h
      let c := (Ly.induce Ey).connectedComponentMk (hex_f b₁ h1).choose
      have hb1Ay : (⟨b₁.1, h1⟩ : Vy) ∈ Ay := by
        rcases Finset.mem_insert.mp b₁.2 with h | h
        · exact (h1 h).elim
        · exact (Finset.mem_filter.mp h).2.choose_spec
      have hb2Ay : (⟨b₂.1, h2⟩ : Vy) ∈ Ay := by
        rcases Finset.mem_insert.mp b₂.2 with h | h
        · exact (h2 h).elim
        · exact (Finset.mem_filter.mp h).2.choose_spec
      let Sc : Finset {x : Vy // x ∈ Ey} := Finset.univ.filter (fun e : {x : Vy // x ∈ Ey} =>
          e ∈ c.supp ∧ (¬ matchingSaturates My e.1 ∨ ∃ a' ∈ Ay, s(a', e.1) ∈ My))
      have hm1 : (hex_f b₁ h1).choose ∈ Sc :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Or.inr ⟨⟨b₁.1, h1⟩, hb1Ay, (hex_f b₁ h1).choose_spec⟩⟩
      have hm2 : (hex_f b₂ h2).choose ∈ Sc :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomp_eq.symm, Or.inr ⟨⟨b₂.1, h2⟩, hb2Ay, (hex_f b₂ h2).choose_spec⟩⟩
      have hSc_card : Sc.card = 1 := by convert hmaxGE.2.2.2 c
      obtain ⟨eu, heu⟩ := Finset.card_eq_one.mp hSc_card
      rw [heu] at hm1 hm2
      have he_eq : (hex_f b₁ h1).choose = (hex_f b₂ h2).choose :=
        (Finset.mem_singleton.mp hm1).trans (Finset.mem_singleton.mp hm2).symm
      have hedge_eq : s(⟨b₁.1, h1⟩, (hex_f b₁ h1).choose.1) = s(⟨b₂.1, h2⟩, (hex_f b₁ h1).choose.1) := by
        by_contra hne
        exact hMy_max.1.2 _ (hex_f b₁ h1).choose_spec _ (he_eq ▸ (hex_f b₂ h2).choose_spec) hne _
          (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
      rcases Sym2.eq_iff.mp hedge_eq with ⟨h, _⟩ | ⟨h', _⟩
      · exact Subtype.ext (congrArg (fun x : Vy => x.1) h)
      · exfalso
        have := hMy_max.1.1 _ (hex_f b₁ h1).choose_spec
        rw [← h'] at this
        exact Ly.loopless.irrefl _ this
    -- Iterate `prev` starting from `a`: since `B` is finite, by pigeonhole `prev^[k] a = y` for some `k`!
    -- (Indeed, if `prev^[k] a ≠ y` for all `k`, pick smallest `j > i` with `prev^[j] a = prev^[i] a`;
    -- if `i > 0`, injectivity of `prev` on `B \ {y}` gives `prev^[j-1] a = prev^[i-1] a`, contradicting minimality;
    -- if `i = 0`, then `prev (prev^[j-1] a) = a`, contradicting `hprev_ne_a`!)
    have hex_hit_y : ∃ k : ℕ, prev^[k] a = ⟨y, hyB⟩ := by
      by_contra hnever
      push Not at hnever
      have hnoty : ∀ k : ℕ, (prev^[k] a).1 ≠ y := fun k h => hnever k (Subtype.ext h)
      have hnot_inj : ¬ Function.Injective (fun k : Fin (Fintype.card B + 1) => prev^[k.val] a) := by
        intro hinj
        have := Fintype.card_le_of_injective _ hinj
        simp at this
      unfold Function.Injective at hnot_inj
      push Not at hnot_inj
      rcases hnot_inj with ⟨i, j, hij, hne⟩
      -- WLOG `i < j`:
      have hpair : ∃ i j : ℕ, i < j ∧ prev^[i] a = prev^[j] a := by
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · exact ⟨i.val, j.val, hlt, hij⟩
        · exact ⟨j.val, i.val, hgt, hij.symm⟩
      -- Minimize `i`:
      have hmin_i : ∀ m : ℕ, (∃ j : ℕ, m < j ∧ prev^[m] a = prev^[j] a) → False := by
        intro m
        induction m with
        | zero =>
          rintro ⟨j, hj, heq⟩
          obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hj)
          rw [Function.iterate_zero_apply, Function.iterate_succ_apply'] at heq
          exact hprev_ne_a (prev^[j'] a) (hnoty j') heq.symm
        | succ m ih =>
          rintro ⟨j, hj, heq⟩
          obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
          exact ih ⟨j', Nat.lt_of_succ_lt_succ hj, hprev_inj _ _ (hnoty m) (hnoty j') heq⟩
      rcases hpair with ⟨i0, j0, hlt, heq⟩
      exact hmin_i i0 ⟨j0, hlt, heq⟩
    have hwalk : ∀ m : ℕ, (∀ r < m, (prev^[r] a).1 ≠ y) →
        Relation.ReflTransGen Dadj (prev^[m] a) a := by
      intro m
      induction m with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ m ih =>
        intro hne
        rw [Function.iterate_succ_apply']
        exact Relation.ReflTransGen.head (hprev_edge (prev^[m] a) (hne m (Nat.lt_succ_self m)))
          (ih fun r hr => hne r (Nat.lt_succ_of_lt hr))
    let kmin := Nat.find hex_hit_y
    have hkmin : prev^[kmin] a = ⟨y, hyB⟩ := Nat.find_spec hex_hit_y
    rw [← hkmin]
    exact hwalk kmin fun r hr h => Nat.find_min hex_hit_y hr (Subtype.ext h)
  -- Claim 2: If `e ∈ (π0 a).supp`, `L.Adj e.1.1 b.1`, and `ReflTransGen Dadj b a`, then `IsAllowedEdge L e.1.1 b.1`!
  have hD_cycle_allowed : ∀ (a b : B) (e : {w : Vy // w ∈ Ey}),
      e ∈ (π0 a).supp → L.Adj e.1.1 b.1 → Relation.ReflTransGen Dadj b a →
      IsAllowedEdge L e.1.1 b.1 := by
    intro a b e he_supp hadj hpath
    have hsimple_path : ∃ (l : List B), l.Nodup ∧
        (∀ (k : ℕ) (hk : k + 1 < l.length), Dadj l[k] l[k + 1]) ∧
        l.head? = some b ∧ l.getLast? = some a := by
      have hgen : ∀ x : B, Relation.ReflTransGen Dadj x a →
          ∃ l : List B, l.Nodup ∧
            (∀ (k : ℕ) (hk : k + 1 < l.length), Dadj l[k] l[k + 1]) ∧
            l.head? = some x ∧ l.getLast? = some a := by
        intro x hx
        induction hx using Relation.ReflTransGen.head_induction_on with
        | refl => exact ⟨[a], List.nodup_singleton a, fun k hk => by simp at hk, rfl, rfl⟩
        | @head u v huv _ ih =>
          rcases ih with ⟨l, hnd, hch, hhd, hlst⟩
          by_cases hu : u ∈ l
          · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hu
            refine ⟨u :: l₂, (List.nodup_append.mp hnd).2.1, ?_, rfl, ?_⟩
            · intro k hk
              have hch' := hch (l₁.length + k) (by simp at hk ⊢; omega)
              have h1 : (l₁ ++ u :: l₂)[l₁.length + k]'(by simp at hk ⊢; omega) = (u :: l₂)[k]'(by omega) := by
                rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
              have h2 : (l₁ ++ u :: l₂)[l₁.length + k + 1]'(by simp at hk ⊢; omega) = (u :: l₂)[k + 1]'hk := by
                rw [List.getElem_append_right (by omega)]
                congr 1; omega
              rwa [h1, h2] at hch'
            · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u l₂)] at hlst
              exact hlst
          · refine ⟨u :: l, List.nodup_cons.mpr ⟨hu, hnd⟩, ?_, rfl, ?_⟩
            · intro k hk
              cases k with
              | zero =>
                cases l with
                | nil => simp at hhd
                | cons w t =>
                  simp only [List.head?_cons, Option.some.injEq] at hhd
                  subst hhd; exact huv
              | succ k =>
                exact hch k (by simp at hk; omega)
            · cases l with
              | nil => simp at hhd
              | cons w t => simpa [List.getLast?_cons_cons] using hlst
      exact hgen b hpath
    rcases hsimple_path with ⟨l, hnd, hch, hhd, hlst⟩
    have hl_ne : l ≠ [] := fun h => by simp [h] at hhd
    have hidx_lt : ∀ x ∈ l, l.idxOf x < l.length := fun x hx => List.idxOf_lt_length_iff.mpr hx
    have hget_idx : ∀ x (hx : x ∈ l), l[l.idxOf x]'(hidx_lt x hx) = x := fun x hx =>
      List.getElem_idxOf (hidx_lt x hx)
    have ha_mem : a ∈ l := List.mem_of_getLast? hlst
    have hb_mem : b ∈ l := List.mem_of_head? hhd
    have hlast_idx : l.idxOf a = l.length - 1 := by
      have hget_last : l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hl_ne) one_pos) = a := by
        have := List.getLast?_eq_some_iff.mp hlst
        rcases this with ⟨l', hl'⟩
        have hlen : l.length = l'.length + 1 := by rw [hl']; simp
        have hq := congrArg (fun xs : List B => xs[l'.length]?) hl'
        simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hq
        have heq_idx : l.length - 1 = l'.length := by omega
        have hget : l[l'.length]? = some (l[l.length - 1]'(by omega)) := by
          rw [← heq_idx]; exact List.getElem?_eq_getElem (by omega)
        rw [hq] at hget
        exact (Option.some.inj hget).symm
      have hidx_get := List.Nodup.idxOf_getElem hnd (l.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hl_ne) one_pos)
      rwa [hget_last] at hidx_get
    have hhead_idx : l.idxOf b = 0 := by
      cases l with
      | nil => exact (hl_ne rfl).elim
      | cons hd tl =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd; simp
    let nextB : B → B := fun x =>
      if hx : x ∈ l then
        if hxa : x = a then b
        else l[l.idxOf x + 1]'(by
          have h1 := hidx_lt x hx
          have hne : l.idxOf x ≠ l.length - 1 := by
            intro heq
            have h2 := hget_idx x hx
            have h3 := hget_idx a ha_mem
            have hlast' := hlast_idx
            have h2' : l[l.idxOf x]? = some x := by rw [List.getElem?_eq_getElem (hidx_lt x hx), h2]
            have h3' : l[l.idxOf a]? = some a := by rw [List.getElem?_eq_getElem (hidx_lt a ha_mem), h3]
            rw [hlast'] at h3'; rw [heq] at h2'
            exact hxa (Option.some.inj (h2'.symm.trans h3'))
          omega)
      else x
    have hnextB_inj : Function.Injective nextB := by
      intro x₁ x₂ hEq
      dsimp only [nextB] at hEq
      split_ifs at hEq with hx1 hxa1 hx2 hxa2 hx2 hxa2
      · exact hxa1.trans hxa2.symm
      · exfalso
        have hidx_eq : l.idxOf b = l.idxOf x₂ + 1 := by
          have := congrArg l.idxOf hEq
          rw [List.Nodup.idxOf_getElem hnd] at this
          exact this
        rw [hhead_idx] at hidx_eq; omega
      · exfalso; rw [← hEq] at hx2; exact hx2 hb_mem
      · exfalso
        have hidx_eq : l.idxOf x₁ + 1 = l.idxOf b := by
          have := congrArg l.idxOf hEq
          rw [List.Nodup.idxOf_getElem hnd] at this
          exact this
        rw [hhead_idx] at hidx_eq; omega
      · have hidx_eq : l.idxOf x₁ + 1 = l.idxOf x₂ + 1 := by
          have := congrArg l.idxOf hEq
          rw [List.Nodup.idxOf_getElem hnd, List.Nodup.idxOf_getElem hnd] at this
          exact this
        have h1 : l.idxOf x₁ = l.idxOf x₂ := by omega
        have := congrArg (fun k => l[k]?) h1
        rw [List.getElem?_eq_getElem (hidx_lt x₁ hx1), List.getElem?_eq_getElem (hidx_lt x₂ hx2),
          hget_idx x₁ hx1, hget_idx x₂ hx2] at this
        exact Option.some.inj this
      · exfalso
        rw [← hEq] at hx2
        exact hx2 (List.getElem_mem _)
      · exfalso; rw [hEq] at hx1; exact hx1 hb_mem
      · exfalso; rw [hEq] at hx1; exact hx1 (List.getElem_mem _)
      · exact hEq
    have hnextB_bij : Function.Bijective nextB :=
      (Fintype.bijective_iff_injective_and_card nextB).mpr ⟨hnextB_inj, rfl⟩
    have hex_edge : ∀ x : B, ∃ ex : {w : Vy // w ∈ Ey}, ex ∈ (π0 x).supp ∧ L.Adj ex.1.1 (nextB x).1 ∧
        (x = a → ex = e) := by
      intro x
      by_cases hxa : x = a
      · rw [hxa]
        have hna : nextB a = b := by dsimp only [nextB]; rw [dif_pos ha_mem, dif_pos rfl]
        exact ⟨e, he_supp, hna.symm ▸ hadj, fun _ => rfl⟩
      · by_cases hxl : x ∈ l
        · have hlt_next : l.idxOf x + 1 < l.length := by
            have h1 := hidx_lt x hxl
            have hne : l.idxOf x ≠ l.length - 1 := by
              intro heq
              have h2 : l[l.idxOf x]? = some x := by rw [List.getElem?_eq_getElem (hidx_lt x hxl), hget_idx x hxl]
              have h3 : l[l.idxOf a]? = some a := by rw [List.getElem?_eq_getElem (hidx_lt a ha_mem), hget_idx a ha_mem]
              rw [hlast_idx] at h3; rw [heq] at h2
              exact hxa (Option.some.inj (h2.symm.trans h3))
            omega
          have hnx : nextB x = l[l.idxOf x + 1]'hlt_next := by
            dsimp only [nextB]; rw [dif_pos hxl, dif_neg hxa]
          have hdadj_step : Dadj x (nextB x) := by
            have hch_idx := hch (l.idxOf x) hlt_next
            rw [hget_idx x hxl] at hch_idx
            rwa [hnx]
          rcases hdadj_step with ⟨ex, hex_supp, hex_adj⟩
          exact ⟨ex, hex_supp, hex_adj, fun h => (hxa h).elim⟩
        · have hnx : nextB x = x := by dsimp only [nextB]; rw [dif_neg hxl]
          have h0 := hπ0_spec x
          exact ⟨partner0 x, h0.1, hnx.symm ▸ (hM0.1.1 _ h0.2).symm, fun h => (hxa h).elim⟩
    choose ex hex_supp hex_adj hex_a using hex_edge
    have hex_Mpiece : ∀ x : B, ∃ Mx : Finset (Sym2 J),
        IsGraphMatching L Mx ∧
        (∀ w : J, matchingSaturates Mx w ↔
          ∃ hw : w ≠ y, ∃ hew : (⟨w, hw⟩ : Vy) ∈ Ey,
            (⟨⟨w, hw⟩, hew⟩ : {u : Vy // u ∈ Ey}) ∈ (π0 x).supp ∧ w ≠ (ex x).1.1) := by
      intro x
      rcases (hcomp_fcy (π0 x)).2 ⟨ex x, hex_supp x⟩ with ⟨Mc, hMc⟩
      let ι : {u : {w : {v : Vy // v ∈ Ey} // w ∈ (π0 x).supp} // u ≠ ⟨ex x, hex_supp x⟩} → J :=
        fun u => u.1.1.1.1
      have hι_inj : Function.Injective ι := fun u₁ u₂ h =>
        Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext h)))
      refine ⟨Mc.image (Sym2.map ι), ⟨?_, ?_⟩, ?_⟩
      · intro e' he'
        rcases Finset.mem_image.mp he' with ⟨e0, he0, rfl⟩
        have hedge := hMc.1.1 e0 he0
        induction e0 using Sym2.ind with | _ u₁ u₂ => exact hedge
      · intro e₁ he₁ e₂ he₂ hne w hw₁ hw₂
        rcases Finset.mem_image.mp he₁ with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_image.mp he₂ with ⟨a₂, ha₂, rfl⟩
        have hne' : a₁ ≠ a₂ := fun h => hne (h ▸ rfl)
        rcases Sym2.mem_map.mp hw₁ with ⟨u₁, hu₁, hu₁_eq⟩
        rcases Sym2.mem_map.mp hw₂ with ⟨u₂, hu₂, hu₂_eq⟩
        have hu_eq : u₁ = u₂ := hι_inj (hu₁_eq.trans hu₂_eq.symm)
        exact hMc.1.2 a₁ ha₁ a₂ ha₂ hne' u₁ hu₁ (hu_eq ▸ hu₂)
      · intro w
        constructor
        · rintro ⟨e', he', hwe'⟩
          rcases Finset.mem_image.mp he' with ⟨a0, _, rfl⟩
          rcases Sym2.mem_map.mp hwe' with ⟨u0, _, rfl⟩
          exact ⟨u0.1.1.1.2, u0.1.1.2, u0.1.2, fun h => u0.2 (Subtype.ext (Subtype.ext (Subtype.ext h)))⟩
        · rintro ⟨hw, hew, hsupp_w, hne_ex⟩
          let u0 : {u : {w : {v : Vy // v ∈ Ey} // w ∈ (π0 x).supp} // u ≠ ⟨ex x, hex_supp x⟩} :=
            ⟨⟨⟨⟨w, hw⟩, hew⟩, hsupp_w⟩, fun h => hne_ex (congrArg (fun z => z.1.1.1) h)⟩
          rcases hMc.2 u0 with ⟨a0, ha0, hu0⟩
          exact ⟨a0.map ι, Finset.mem_image_of_mem _ ha0, Sym2.mem_map.mpr ⟨u0, hu0, rfl⟩⟩
    choose Mpiece hMpiece_m hMpiece_sat using hex_Mpiece
    -- Also take `MRy` (the `Ry` part of `M0`, or from `hPM_Ry`) lifted to `Sym2 J`:
    have hex_MRy : ∃ MRy : Finset (Sym2 J), IsGraphMatching L MRy ∧
        ∀ w : J, matchingSaturates MRy w ↔ ∃ hw : w ≠ y, (⟨w, hw⟩ : Vy) ∈ Ry := by
      rcases hPM_Ry with ⟨Mr, hMr⟩
      let ι : {v : Vy // v ∈ Ry} → J := fun u => u.1.1
      have hι_inj : Function.Injective ι := fun u₁ u₂ h => Subtype.ext (Subtype.ext h)
      refine ⟨Mr.image (Sym2.map ι), ⟨?_, ?_⟩, ?_⟩
      · intro e' he'
        rcases Finset.mem_image.mp he' with ⟨a0, ha0, rfl⟩
        have hedge := hMr.1.1 a0 ha0
        induction a0 using Sym2.ind with | _ u₁ u₂ => exact hedge
      · intro e₁ he₁ e₂ he₂ hne w hw₁ hw₂
        rcases Finset.mem_image.mp he₁ with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_image.mp he₂ with ⟨a₂, ha₂, rfl⟩
        have hne' : a₁ ≠ a₂ := fun h => hne (h ▸ rfl)
        rcases Sym2.mem_map.mp hw₁ with ⟨u₁, hu₁, hu₁_eq⟩
        rcases Sym2.mem_map.mp hw₂ with ⟨u₂, hu₂, hu₂_eq⟩
        exact hMr.1.2 a₁ ha₁ a₂ ha₂ hne' u₁ hu₁ ((hι_inj (hu₁_eq.trans hu₂_eq.symm)) ▸ hu₂)
      · intro w
        constructor
        · rintro ⟨e', he', hwe'⟩
          rcases Finset.mem_image.mp he' with ⟨a0, _, rfl⟩
          rcases Sym2.mem_map.mp hwe' with ⟨u0, _, rfl⟩
          exact ⟨u0.1.2, u0.2⟩
        · rintro ⟨hw, hR⟩
          rcases hMr.2 ⟨⟨w, hw⟩, hR⟩ with ⟨a0, ha0, hu0⟩
          exact ⟨a0.map ι, Finset.mem_image_of_mem _ ha0, Sym2.mem_map.mpr ⟨_, hu0, rfl⟩⟩
    rcases hex_MRy with ⟨MRy, hMRy_m, hMRy_sat⟩
    -- Build the rotated perfect matching `Mrot := Mcross ∪ (⋃ x, Mpiece x) ∪ MRy`!
    let Mcross : Finset (Sym2 J) := Finset.univ.image (fun x : B => s((ex x).1.1, (nextB x).1))
    let Mpieces : Finset (Sym2 J) := Finset.univ.biUnion Mpiece
    let Mrot : Finset (Sym2 J) := Mcross ∪ Mpieces ∪ MRy
    -- Helper: classify every vertex `w : J` into disjoint `B`, `Ey`, `Ry`:
    have hdisj_B_Ey : ∀ (x : B) (u : {v : Vy // v ∈ Ey}), x.1 ≠ u.1.1 := by
      intro x u hEq
      by_cases hxy : x.1 = y
      · exact u.1.2 (hEq.symm.trans hxy)
      · have hxAy : (⟨x.1, hxy⟩ : Vy) ∈ Ay := by
          rcases Finset.mem_insert.mp x.2 with h | h
          · exact (hxy h).elim
          · exact (Finset.mem_filter.mp h).2.choose_spec
        have hu_eq : u.1 = ⟨x.1, hxy⟩ := Subtype.ext hEq.symm
        exact Set.disjoint_left.mp hdy.1 (hu_eq ▸ u.2) hxAy
    have hdisj_B_Ry : ∀ (x : B) (r : Vy), r ∈ Ry → x.1 ≠ r.1 := by
      intro x r hr hEq
      by_cases hxy : x.1 = y
      · exact r.2 (hEq.symm.trans hxy)
      · have hxAy : (⟨x.1, hxy⟩ : Vy) ∈ Ay := by
          rcases Finset.mem_insert.mp x.2 with h | h
          · exact (hxy h).elim
          · exact (Finset.mem_filter.mp h).2.choose_spec
        have hr_eq : r = ⟨x.1, hxy⟩ := Subtype.ext hEq.symm
        exact Set.disjoint_left.mp hdy.2.2 hxAy (hr_eq ▸ hr)
    have hdisj_Ey_Ry : ∀ (u : {v : Vy // v ∈ Ey}) (r : Vy), r ∈ Ry → u.1.1 ≠ r.1 := by
      intro u r hr hEq
      exact Set.disjoint_left.mp hdy.2.1 u.2 ((Subtype.ext hEq) ▸ hr)
    have hex_inj : Function.Injective (fun x : B => (ex x).1.1) := by
      intro x₁ x₂ hEq
      have hu_eq : ex x₁ = ex x₂ := Subtype.ext (Subtype.ext hEq)
      have h1 := hex_supp x₁
      have h2 := hex_supp x₂
      rw [← hu_eq] at h2
      exact hπ0_bij.1 (h1.symm.trans h2)
    -- Verify `Mrot` is a perfect matching of `L` containing `s(e.1.1, b.1)`!
    refine ⟨Mrot, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · -- All edges of `Mrot` are in `L.edgeSet`
      intro e' he'
      rcases Finset.mem_union.mp he' with h1 | hRy
      · rcases Finset.mem_union.mp h1 with hCr | hPc
        · rcases Finset.mem_image.mp hCr with ⟨x, _, rfl⟩
          exact hex_adj x
        · rcases Finset.mem_biUnion.mp hPc with ⟨x, _, hx⟩
          exact (hMpiece_m x).1 e' hx
      · exact hMRy_m.1 e' hRy
    · -- Disjointness of distinct edges of `Mrot`:
      intro e₁ he₁ e₂ he₂ hne w hw₁ hw₂
      -- Each of `Mcross`, `Mpiece x`, `MRy` covers pairwise disjoint subsets of `J`!
      have hmem_Mcross : ∀ e' ∈ Mcross, ∀ v ∈ e',
          (∃ x : B, v = (ex x).1.1 ∧ e' = s((ex x).1.1, (nextB x).1)) ∨
          (∃ x : B, v = (nextB x).1 ∧ e' = s((ex x).1.1, (nextB x).1)) := by
        intro e' he' v hv
        rcases Finset.mem_image.mp he' with ⟨x, _, rfl⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact Or.inl ⟨x, rfl, rfl⟩
        · exact Or.inr ⟨x, rfl, rfl⟩
      have hmem_Mpiece : ∀ x : B, ∀ e' ∈ Mpiece x, ∀ v ∈ e',
          ∃ hw : v ≠ y, ∃ hew : (⟨v, hw⟩ : Vy) ∈ Ey,
            (⟨⟨v, hw⟩, hew⟩ : {u : Vy // u ∈ Ey}) ∈ (π0 x).supp ∧ v ≠ (ex x).1.1 := by
        intro x e' he' v hv
        exact (hMpiece_sat x v).mp ⟨e', he', hv⟩
      have hmem_MRy : ∀ e' ∈ MRy, ∀ v ∈ e', ∃ hw : v ≠ y, (⟨v, hw⟩ : Vy) ∈ Ry :=
        fun e' he' v hv => (hMRy_sat v).mp ⟨e', he', hv⟩
      -- Case split on which of the 3 parts `e₁` and `e₂` belong to!
      have hclass : ∀ e' ∈ Mrot, e' ∈ Mcross ∨ (∃ x : B, e' ∈ Mpiece x) ∨ e' ∈ MRy := by
        intro e' he'
        rcases Finset.mem_union.mp he' with h1 | hRy
        · rcases Finset.mem_union.mp h1 with hCr | hPc
          · exact Or.inl hCr
          · rcases Finset.mem_biUnion.mp hPc with ⟨x, _, hx⟩; exact Or.inr (Or.inl ⟨x, hx⟩)
        · exact Or.inr (Or.inr hRy)
      rcases hclass e₁ he₁ with h1 | ⟨x₁, h1⟩ | h1 <;> rcases hclass e₂ he₂ with h2 | ⟨x₂, h2⟩ | h2
      · -- Both in `Mcross`:
        rcases hmem_Mcross e₁ h1 w hw₁ with ⟨x₁, rfl, rfl⟩ | ⟨x₁, rfl, rfl⟩ <;>
        rcases hmem_Mcross e₂ h2 _ hw₂ with ⟨x₂, hEq, rfl⟩ | ⟨x₂, hEq, rfl⟩
        · exact hne (by rw [hex_inj hEq])
        · exact hdisj_B_Ey (nextB x₂) (ex x₁) hEq.symm
        · exact hdisj_B_Ey (nextB x₁) (ex x₂) hEq
        · exact hne (by rw [hnextB_inj (Subtype.ext hEq)])
      · -- `e₁ ∈ Mcross`, `e₂ ∈ Mpiece x₂`:
        rcases hmem_Mpiece x₂ e₂ h2 w hw₂ with ⟨hw, hew, hsupp2, hne2⟩
        rcases hmem_Mcross e₁ h1 w hw₁ with ⟨x₁, hEq, _⟩ | ⟨x₁, hEq, _⟩
        · have hx_eq : x₁ = x₂ := by
            have h1s := hex_supp x₁
            have hu_eq : ex x₁ = ⟨⟨w, hw⟩, hew⟩ := Subtype.ext (Subtype.ext hEq.symm)
            rw [hu_eq] at h1s
            exact hπ0_bij.1 (h1s.symm.trans hsupp2)
          subst hx_eq; exact hne2 hEq
        · exact hdisj_B_Ey (nextB x₁) ⟨⟨w, hw⟩, hew⟩ hEq.symm
      · -- `e₁ ∈ Mcross`, `e₂ ∈ MRy`:
        rcases hmem_MRy e₂ h2 w hw₂ with ⟨hw, hR⟩
        rcases hmem_Mcross e₁ h1 w hw₁ with ⟨x₁, hEq, _⟩ | ⟨x₁, hEq, _⟩
        · exact hdisj_Ey_Ry (ex x₁) ⟨w, hw⟩ hR hEq.symm
        · exact hdisj_B_Ry (nextB x₁) ⟨w, hw⟩ hR hEq.symm
      · -- `e₁ ∈ Mpiece x₁`, `e₂ ∈ Mcross`:
        rcases hmem_Mpiece x₁ e₁ h1 w hw₁ with ⟨hw, hew, hsupp1, hne1⟩
        rcases hmem_Mcross e₂ h2 w hw₂ with ⟨x₂, hEq, _⟩ | ⟨x₂, hEq, _⟩
        · have hx_eq : x₂ = x₁ := by
            have h2s := hex_supp x₂
            have hu_eq : ex x₂ = ⟨⟨w, hw⟩, hew⟩ := Subtype.ext (Subtype.ext hEq.symm)
            rw [hu_eq] at h2s
            exact hπ0_bij.1 (h2s.symm.trans hsupp1)
          subst hx_eq; exact hne1 hEq
        · exact hdisj_B_Ey (nextB x₂) ⟨⟨w, hw⟩, hew⟩ hEq.symm
      · -- `e₁ ∈ Mpiece x₁`, `e₂ ∈ Mpiece x₂`:
        rcases hmem_Mpiece x₁ e₁ h1 w hw₁ with ⟨hw, hew, hsupp1, _⟩
        rcases hmem_Mpiece x₂ e₂ h2 w hw₂ with ⟨_, _, hsupp2, _⟩
        have hx_eq : x₁ = x₂ := hπ0_bij.1 (hsupp1.symm.trans hsupp2)
        subst hx_eq
        exact (hMpiece_m x₁).2 e₁ h1 e₂ h2 hne w hw₁ hw₂
      · -- `e₁ ∈ Mpiece x₁`, `e₂ ∈ MRy`:
        rcases hmem_Mpiece x₁ e₁ h1 w hw₁ with ⟨hw, hew, _, _⟩
        rcases hmem_MRy e₂ h2 w hw₂ with ⟨_, hR⟩
        exact hdisj_Ey_Ry ⟨⟨w, hw⟩, hew⟩ ⟨w, hw⟩ hR rfl
      · -- `e₁ ∈ MRy`, `e₂ ∈ Mcross`:
        rcases hmem_MRy e₁ h1 w hw₁ with ⟨hw, hR⟩
        rcases hmem_Mcross e₂ h2 w hw₂ with ⟨x₂, hEq, _⟩ | ⟨x₂, hEq, _⟩
        · exact hdisj_Ey_Ry (ex x₂) ⟨w, hw⟩ hR hEq.symm
        · exact hdisj_B_Ry (nextB x₂) ⟨w, hw⟩ hR hEq.symm
      · -- `e₁ ∈ MRy`, `e₂ ∈ Mpiece x₂`:
        rcases hmem_MRy e₁ h1 w hw₁ with ⟨hw, hR⟩
        rcases hmem_Mpiece x₂ e₂ h2 w hw₂ with ⟨_, hew, _, _⟩
        exact hdisj_Ey_Ry ⟨⟨w, hw⟩, hew⟩ ⟨w, hw⟩ hR rfl
      · -- Both in `MRy`:
        exact hMRy_m.2 e₁ h1 e₂ h2 hne w hw₁ hw₂
    · -- Saturation of every vertex `w : J`:
      intro w
      by_cases hwB : w ∈ B
      · obtain ⟨x, hx⟩ := hnextB_bij.2 ⟨w, hwB⟩
        refine ⟨s((ex x).1.1, (nextB x).1),
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))), ?_⟩
        rw [hx]; exact Sym2.mem_mk_right _ _
      · have hwy : w ≠ y := fun h => hwB (h ▸ hyB)
        rcases hpy ⟨w, hwy⟩ with hwE | hwA | hwR
        · let c := (Ly.induce Ey).connectedComponentMk ⟨⟨w, hwy⟩, hwE⟩
          let x := π0_equiv.symm c
          have hpx : π0 x = c := π0_equiv.apply_symm_apply c
          by_cases hwe : w = (ex x).1.1
          · refine ⟨s((ex x).1.1, (nextB x).1),
              Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))), ?_⟩
            rw [hwe]; exact Sym2.mem_mk_left _ _
          · rcases (hMpiece_sat x w).mpr ⟨hwy, hwE, hpx.symm ▸ rfl, hwe⟩ with ⟨e', he', hwe'⟩
            exact ⟨e', Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, he'⟩)), hwe'⟩
        · exfalso
          exact hwB (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwy, hwA⟩))
        · rcases (hMRy_sat w).mpr ⟨hwy, hwR⟩ with ⟨e', he', hwe'⟩
          exact ⟨e', Finset.mem_union_right _ he', hwe'⟩
    · -- `s(e.1.1, b.1) ∈ Mrot`:
      have hna : nextB a = b := by dsimp only [nextB]; rw [dif_pos ha_mem, dif_pos rfl]
      have hea : ex a = e := hex_a a rfl
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      rw [← hna, ← hea]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
  -- Claim 3: `allowedCoverSet K q J y ⊆ B`, and every `z ∈ B₀` reaches `y` in `Dadj`!
  -- Define `sccTag : J → Option B` sending `b ∈ B ↦ some b`, `e ∈ (π0 a).supp ↦ some a`, `r ∈ Ry ↦ none`!
  let sccTag : J → Option B := fun w =>
    if hwB : w ∈ B then some ⟨w, hwB⟩
    else
      if hwy : w ≠ y then
        if hwE : (⟨w, hwy⟩ : Vy) ∈ Ey then
          some (π0_equiv.symm ((Ly.induce Ey).connectedComponentMk ⟨⟨w, hwy⟩, hwE⟩))
        else none
      else none
  -- Key: along ANY allowed edge `u ~ v` in `L`, if `sccTag u = some a`, then `sccTag v = some b`
  -- with `ReflTransGen Dadj b a`!
  have htag_step : ∀ u v : J, IsAllowedEdge L u v → ∀ a : B, sccTag u = some a →
      ∃ b : B, sccTag v = some b ∧ Relation.ReflTransGen Dadj b a := by
    intro u v ⟨M, hM, huvM⟩ a htag_u
    obtain ⟨πM, partnerM, hπM_bij, hπM_spec, hM_Ry⟩ := hpiece_assign M hM
    -- Define permutation `σ : B → B` by `σ x = π0_equiv.symm (πM x)`!
    -- For every `x : B`, `Dadj (σ x) x` holds (witnessed by `partnerM x ∈ (πM x).supp = (π0 (σ x)).supp`!).
    let σ : B → B := fun x => π0_equiv.symm (πM x)
    have hσ_bij : Function.Bijective σ := π0_equiv.symm.bijective.comp hπM_bij
    have hσ_edge : ∀ x : B, Dadj (σ x) x := by
      intro x
      refine ⟨partnerM x, ?_, (hM.1.1 _ (hπM_spec x).2).symm⟩
      have h1 : π0 (σ x) = πM x := π0_equiv.apply_symm_apply (πM x)
      rw [h1]; exact (hπM_spec x).1
    -- Since `σ` is a bijection on finite `B`, for every `x : B`, `ReflTransGen Dadj x (σ x)` too!
    have hσ_back : ∀ x : B, Relation.ReflTransGen Dadj x (σ x) := by
      intro x
      -- By finiteness of `B`, `σ^[k] x = x` for some `k ≥ 1`!
      have hex_per : ∃ k : ℕ, 1 ≤ k ∧ σ^[k] x = x := by
        have hnot_inj : ¬ Function.Injective (fun n : Fin (Fintype.card B + 1) => σ^[n.val] x) := by
          intro hinj; have := Fintype.card_le_of_injective _ hinj; simp at this
        unfold Function.Injective at hnot_inj; push Not at hnot_inj
        rcases hnot_inj with ⟨i, j, hij, hne⟩
        have hpair : ∃ i j : ℕ, i < j ∧ σ^[i] x = σ^[j] x := by
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · exact ⟨i.val, j.val, hlt, hij⟩
          · exact ⟨j.val, i.val, hgt, hij.symm⟩
        rcases hpair with ⟨i0, j0, hlt, heq⟩
        -- Cancel `σ` `i0` times using `hσ_bij.1`!
        have hcancel : ∀ m n : ℕ, σ^[m] (σ^[n] x) = σ^[m] x → σ^[n] x = x := by
          intro m n
          induction m with
          | zero => exact id
          | succ m ih =>
            intro h
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
            exact ih (hσ_bij.1 h)
        refine ⟨j0 - i0, by omega, hcancel i0 (j0 - i0) ?_⟩
        rw [← Function.iterate_add_apply, show i0 + (j0 - i0) = j0 by omega]
        exact heq.symm
      rcases hex_per with ⟨k, hk1, hkx⟩
      -- Walk backwards along `σ`: `σ^[m] (σ x) →* σ x` for all `m`!
      have hwalk_σ : ∀ m : ℕ, Relation.ReflTransGen Dadj (σ^[m] (σ x)) (σ x) := by
        intro m
        induction m with
        | zero => exact Relation.ReflTransGen.refl
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          exact Relation.ReflTransGen.head (hσ_edge (σ^[m] (σ x))) ih
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have h1 := hwalk_σ k'
      rw [← Function.iterate_succ_apply, hkx] at h1
      exact h1
    -- Helper: if `x ∈ B` and `s(x.1, w) ∈ M`, then `w = (partnerM x).1.1` and `sccTag w = some (σ x)`!
    have hmatch_B_partner : ∀ (x : B) (w : J), s(x.1, w) ∈ M →
        w = (partnerM x).1.1 ∧ sccTag w = some (σ x) := by
      intro x w hxwM
      have hpxM := (hπM_spec x).2
      have he_eq : s(x.1, w) = s(x.1, (partnerM x).1.1) := by
        by_contra hne
        exact hM.1.2 _ hxwM _ hpxM hne x.1 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      have hw_eq : w = (partnerM x).1.1 := by
        rcases Sym2.eq_iff.mp he_eq with ⟨_, h⟩ | ⟨_, h''⟩
        · exact h
        · exfalso
          have := hM.1.1 _ hxwM; rw [h''] at this; exact L.loopless.irrefl _ this
      refine ⟨hw_eq, ?_⟩
      subst hw_eq
      have hnotB : (partnerM x).1.1 ∉ B := by
        intro hB
        have := hM_Ry
        by_cases hxy : (partnerM x).1.1 = y
        · exact (partnerM x).1.2 hxy
        · have hA : (partnerM x).1 ∈ Ay := by
            rcases Finset.mem_insert.mp hB with h | h
            · exact (hxy h).elim
            · exact (Finset.mem_filter.mp h).2.choose_spec
          exact Set.disjoint_left.mp hdy.1 (partnerM x).2 hA
      have hpy' : (partnerM x).1.1 ≠ y := (partnerM x).1.2
      dsimp only [sccTag]
      rw [dif_neg hnotB, dif_pos hpy', dif_pos (partnerM x).2]
      congr 1
      have : (Ly.induce Ey).connectedComponentMk (partnerM x) = πM x := (hπM_spec x).1
      simpa [σ] using congrArg π0_equiv.symm this
    -- Now case split on whether `u ∈ B` or `u ∈ Ey`!
    by_cases huB : u ∈ B
    · have ha_eq : a = ⟨u, huB⟩ := Option.some.inj (by simpa [sccTag, dif_pos huB] using htag_u.symm)
      subst ha_eq
      obtain ⟨_, htag_v⟩ := hmatch_B_partner ⟨u, huB⟩ v huvM
      exact ⟨σ ⟨u, huB⟩, htag_v, Relation.ReflTransGen.single (hσ_edge ⟨u, huB⟩)⟩
    · have huy : u ≠ y := fun h => huB (h ▸ hyB)
      have huE : (⟨u, huy⟩ : Vy) ∈ Ey := by
        dsimp only [sccTag] at htag_u
        rw [dif_neg huB, dif_pos huy] at htag_u
        split_ifs at htag_u with hE
        exact hE
      have ha_eq : a = π0_equiv.symm ((Ly.induce Ey).connectedComponentMk ⟨⟨u, huy⟩, huE⟩) := by
        dsimp only [sccTag] at htag_u
        rw [dif_neg huB, dif_pos huy, dif_pos huE] at htag_u
        exact (Option.some.inj htag_u).symm
      by_cases hvB : v ∈ B
      · obtain ⟨hu_eq, htag_u'⟩ := hmatch_B_partner ⟨v, hvB⟩ u (by simpa [Sym2.eq_swap] using huvM)
        have ha_σ : a = σ ⟨v, hvB⟩ := Option.some.inj (htag_u.symm.trans htag_u')
        refine ⟨⟨v, hvB⟩, by simp [sccTag, dif_pos hvB], ?_⟩
        rw [ha_σ]; exact hσ_back ⟨v, hvB⟩
      · have hvy : v ≠ y := fun h => hvB (h ▸ hyB)
        -- `v` cannot be in `Ay` (since `v ∉ B`) and cannot be in `Ry` (since `M` matches `Ry` inside `Ry`!),
        -- so `v ∈ Ey`, and `u ~ v` in `Ly.induce Ey` puts `u` and `v` in the SAME piece `π0 a`!
        have hvE : (⟨v, hvy⟩ : Vy) ∈ Ey := by
          rcases hpy ⟨v, hvy⟩ with hE | hA | hR
          · exact hE
          · exact (hvB (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy, hA⟩))).elim
          · exfalso
            rcases hM_Ry ⟨v, hvy⟩ hR with ⟨r', hr', hvr'M⟩
            have he_eq : s(v, u) = s(v, r'.1) := by
              by_contra hne
              exact hM.1.2 _ (by simpa [Sym2.eq_swap] using huvM) _ hvr'M hne v
                (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
            rcases Sym2.eq_iff.mp he_eq with ⟨_, hEq⟩ | ⟨_, hEq⟩
            · have hsub : (⟨u, huy⟩ : Vy) = r' := Subtype.ext hEq
              exact Set.disjoint_left.mp hdy.2.1 huE (hsub ▸ hr')
            · have := hM.1.1 _ huvM; rw [hEq] at this; exact L.loopless.irrefl _ this
        have hcomp_eq : (Ly.induce Ey).connectedComponentMk ⟨⟨v, hvy⟩, hvE⟩ =
            (Ly.induce Ey).connectedComponentMk ⟨⟨u, huy⟩, huE⟩ := by
          apply SimpleGraph.ConnectedComponent.sound
          exact SimpleGraph.Adj.reachable (G := Ly.induce Ey) (hM.1.1 _ huvM).symm
        refine ⟨a, ?_, Relation.ReflTransGen.refl⟩
        dsimp only [sccTag]
        rw [dif_neg hvB, dif_pos hvy, dif_pos hvE, hcomp_eq, ← ha_eq]
  -- Clean generalized induction on `SimpleGraph.Walk`:
  have hwalk_tag : ∀ (u v : J) (p : (allowedSubgraph L).Walk u v) (a : B),
      sccTag u = some a → ∃ b : B, sccTag v = some b ∧ Relation.ReflTransGen Dadj b a := by
    intro u v p
    induction p with
    | nil => intro a ha; exact ⟨a, ha, Relation.ReflTransGen.refl⟩
    | @cons u w v huw rest ih =>
      intro a ha
      obtain ⟨c, hc, hca⟩ := htag_step u w huw a ha
      obtain ⟨b, hb, hbc⟩ := ih c hc
      exact ⟨b, hb, hbc.trans hca⟩
  have hB0_spec : ∀ z : J, z ∈ allowedCoverSet K q J y →
      ∃ hzB : z ∈ B, Relation.ReflTransGen Dadj ⟨z, hzB⟩ ⟨y, hyB⟩ := by
    intro z hz
    rcases hz with rfl | ⟨hreach, hnoPM⟩
    · exact ⟨hyB, Relation.ReflTransGen.refl⟩
    · obtain ⟨p⟩ := hreach
      obtain ⟨b, hb_tag, hby⟩ := hwalk_tag y z p ⟨y, hyB⟩ (by simp [sccTag, dif_pos hyB])
      -- Show `z ∈ B`!
      have hzB : z ∈ B := by
        by_contra hnotB
        have hzy : z ≠ y := fun h => hnotB (h ▸ hyB)
        -- Since `sccTag z = some b` and `z ∉ B`, we must have `⟨z, hzy⟩ ∈ Ey`!
        have hzEy : (⟨z, hzy⟩ : Vy) ∈ Ey := by
          dsimp only [sccTag] at hb_tag
          rw [dif_neg hnotB, dif_pos hzy] at hb_tag
          split_ifs at hb_tag with hE
          exact hE
        -- Yet `⟨z, hzy⟩ ∈ Ey = geExposable Ly` means some maximum matching `My` of `Ly` leaves `z`
        -- unsaturated, which gives a perfect matching of `L.induce {w : J | w ≠ y ∧ w ≠ z}`, contradicting `hnoPM`!
        rcases hzEy with ⟨My, hMy_max, hz_unsat⟩
        have h2My : 2 * My.card = J.card - 2 := by
          obtain ⟨Mmax, hMmax, hcard⟩ := exists_isMaximumMatching Ly
          have h1 : My.card ≤ Mmax.card := hMmax.2 My hMy_max.1
          have h2 : Mmax.card ≤ My.card := hMy_max.2 Mmax hMmax.1
          omega
        -- Every vertex `w : Vy` with `w ≠ ⟨z, hzy⟩` is saturated by `My`!
        have hsat_other : ∀ w : Vy, w ≠ ⟨z, hzy⟩ → matchingSaturates My w := by
          have hsat_card := card_saturated_eq_two_mul Ly hMy_max.1
          have hsub : Finset.univ.filter (fun w : Vy => matchingSaturates My w) ⊆
              Finset.univ.erase ⟨z, hzy⟩ := by
            intro w hw
            refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
            rw [h] at hw; exact hz_unsat (Finset.mem_filter.mp hw).2
          have hcard_er : (Finset.univ.erase (⟨z, hzy⟩ : Vy)).card = J.card - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hVy_card]; omega
          have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hsat_card, h2My, hcard_er])
          intro w hw
          have : w ∈ Finset.univ.filter (fun w : Vy => matchingSaturates My w) := by
            rw [heq]; exact Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩
          exact (Finset.mem_filter.mp this).2
        -- Lift `My` to a perfect matching of `L.induce {w : J | w ≠ y ∧ w ≠ z}`!
        let emb : {w : J // w ≠ y ∧ w ≠ z} → Vy := fun w => ⟨w.1, w.2.1⟩
        have hemb_inj : Function.Injective emb := fun a b h => Subtype.ext (congrArg (fun x : Vy => x.1) h)
        let M' : Finset (Sym2 {w : J // w ≠ y ∧ w ≠ z}) := Finset.univ.filter (fun e => e.map emb ∈ My)
        apply hnoPM
        refine ⟨M', ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne w hw₁ hw₂ => ?_⟩, fun w => ?_⟩
        · have hedge := hMy_max.1.1 _ (Finset.mem_filter.mp he).2
          induction e using Sym2.ind with | _ a b => exact hedge
        · have hne' : e₁.map emb ≠ e₂.map emb := fun h => hne (Sym2.map.injective hemb_inj h)
          exact hMy_max.1.2 _ (Finset.mem_filter.mp he₁).2 _ (Finset.mem_filter.mp he₂).2 hne' (emb w)
            (Sym2.mem_map.mpr ⟨w, hw₁, rfl⟩) (Sym2.mem_map.mpr ⟨w, hw₂, rfl⟩)
        · rcases hsat_other (emb w) (fun h => w.2.2 (congrArg (fun x : Vy => x.1) h)) with ⟨e, heMy, hwe⟩
          induction e using Sym2.ind with
          | _ a b =>
            have ha_ne : a.1 ≠ z := fun h =>
              hz_unsat ⟨s(a, b), heMy, (show (⟨z, hzy⟩ : Vy) = a from Subtype.ext h.symm) ▸ Sym2.mem_mk_left _ _⟩
            have hb_ne : b.1 ≠ z := fun h =>
              hz_unsat ⟨s(a, b), heMy, (show (⟨z, hzy⟩ : Vy) = b from Subtype.ext h.symm) ▸ Sym2.mem_mk_right _ _⟩
            refine ⟨s(⟨a.1, a.2, ha_ne⟩, ⟨b.1, b.2, hb_ne⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · exact heMy
            · rcases Sym2.mem_iff.mp hwe with h | h
              · exact Sym2.mem_iff.mpr (Or.inl (Subtype.ext (congrArg (fun x : Vy => x.1) h)))
              · exact Sym2.mem_iff.mpr (Or.inr (Subtype.ext (congrArg (fun x : Vy => x.1) h)))
      have hb_eq : b = ⟨z, hzB⟩ := Option.some.inj (by simpa [sccTag, dif_pos hzB] using hb_tag.symm)
      exact ⟨hzB, hb_eq ▸ hby⟩
  -- Step 4: Every `L`-edge between `B₀` and `Ey` is allowed in `L`!
  have hB0_Ey_allowed : ∀ (z : J) (e : {w : Vy // w ∈ Ey}),
      z ∈ allowedCoverSet K q J y → L.Adj e.1.1 z → IsAllowedEdge L e.1.1 z := by
    intro z e hzB0 hadj
    obtain ⟨hzB, hzy_path⟩ := hB0_spec z hzB0
    let a : B := π0_equiv.symm ((Ly.induce Ey).connectedComponentMk e)
    have he_supp : e ∈ (π0 a).supp := by
      have : π0 a = (Ly.induce Ey).connectedComponentMk e := π0_equiv.apply_symm_apply _
      rw [this]; rfl
    exact hD_cycle_allowed a ⟨z, hzB⟩ e he_supp hadj (hzy_path.trans (hD_reach_from_y a))
  -- Step 5: Assemble `IsSparseBarrier K q J false B ∅`!
  refine ⟨B, ?_, hBne⟩
  refine ⟨Finset.disjoint_empty_right B, ?_, (sparse_cond23_of_empty H hTF_H B).1,
    (sparse_cond23_of_empty H hTF_H B).2⟩
  intro u v huv_supp
  refine ⟨∅, Finset.empty_subset _, ?_⟩
  -- `SD := B ∪ {u, v} ∪ ∅ = B ∪ {u, v}`.
  -- Show `SD.card ≤ oddComponentsCount (L.induce {w : J | w ∉ SD})`, then apply `oddComponentsCount_mono_le`!
  let SD : Finset J := B ∪ {u, v} ∪ ∅
  have hL_le_H : oddComponentsCount (L.induce {w : J | w ∉ SD}) ≤
      oddComponentsCount (H.induce {w : J | w ∉ SD}) :=
    oddComponentsCount_mono_le _ _ (fun a b h => hH_le_L a.1 b.1 h)
  suffices hL_bound : SD.card ≤ oddComponentsCount (L.induce {w : J | w ∉ SD}) by
    simp only [Bool.false_eq_true, ↓reduceIte]
    convert hL_bound.trans hL_le_H
  -- WLOG `u ∈ B₀` (by symmetry of `IsSupportedPair` and `{u, v}`!):
  have hmain_uv : ∀ a b : J, IsSupportedPair K q a.1 b.1 → a ∈ allowedCoverSet K q J y →
      (B ∪ {a, b}).card ≤ oddComponentsCount (L.induce {w : J | w ∉ B ∪ {a, b}}) := by
    intro a b hab haB0
    obtain ⟨haB, _⟩ := hB0_spec a haB0
    have hab_L : L.Adj a b := Or.inr hab
    have hab_not_all : ¬ IsAllowedEdge L a b := hno_allowed_supp a b hab
    -- `b` cannot lie in `Ey`!
    have hb_not_Ey : ∀ hby : b ≠ y, (⟨b, hby⟩ : Vy) ∉ Ey := by
      intro hby hbE
      have hall := hB0_Ey_allowed a ⟨⟨b, hby⟩, hbE⟩ haB0 hab_L.symm
      rcases hall with ⟨M, hM, heM⟩
      exact hab_not_all ⟨M, hM, by simpa [Sym2.eq_swap] using heM⟩
    -- Notice: every vertex of `Ey` lies outside `B ∪ {a, b}` (since `a ∈ B` and `b ∉ Ey`),
    -- and no `L`-edge joins `Ey` to `Ry` (`hnoERy`), so EVERY component of `Ly.induce Ey` embeds
    -- cleanly as an odd component of `L.induce {w : J | w ∉ B ∪ {a, b}}`!
    let S := B ∪ {a, b}
    have hEy_not_S : ∀ e : {w : Vy // w ∈ Ey}, e.1.1 ∉ S := by
      intro e heS
      rcases Finset.mem_union.mp heS with heB | heab
      · by_cases hey : e.1.1 = y
        · exact e.1.2 hey
        · have heA : e.1 ∈ Ay := by
            rcases Finset.mem_insert.mp heB with h | h
            · exact (hey h).elim
            · exact (Finset.mem_filter.mp h).2.choose_spec
          exact Set.disjoint_left.mp hdy.1 e.2 heA
      · rcases Finset.mem_insert.mp heab with heq | heq'
        · have : e.1.1 ∈ B := heq ▸ haB
          by_cases hey : e.1.1 = y
          · exact e.1.2 hey
          · have heA : e.1 ∈ Ay := by
              rcases Finset.mem_insert.mp this with h | h
              · exact (hey h).elim
              · exact (Finset.mem_filter.mp h).2.choose_spec
            exact Set.disjoint_left.mp hdy.1 e.2 heA
        · have heqb : e.1.1 = b := Finset.mem_singleton.mp heq'
          have hby : b ≠ y := heqb ▸ e.1.2
          have hesub : e.1 = (⟨b, hby⟩ : Vy) := Subtype.ext heqb
          exact hb_not_Ey hby (hesub ▸ e.2)
    let LS := L.induce {w : J | w ∉ S}
    let embE : {w : Vy // w ∈ Ey} → {w : J // w ∉ S} := fun e => ⟨e.1.1, hEy_not_S e⟩
    let mapE : (Ly.induce Ey).ConnectedComponent → LS.ConnectedComponent :=
      SimpleGraph.ConnectedComponent.map ⟨embE, fun h => h⟩
    have hLS_stay_Ey : ∀ (x z : {w : J // w ∉ S}), LS.Reachable x z →
        (∃ hx : x.1 ≠ y, (⟨x.1, hx⟩ : Vy) ∈ Ey) → (∃ hz : z.1 ≠ y, (⟨z.1, hz⟩ : Vy) ∈ Ey) := by
      intro x z hreach
      obtain ⟨p⟩ := hreach
      induction p with
      | nil => exact id
      | @cons u1 u2 u3 h12 _ ih =>
        intro ⟨hu1y, hu1E⟩
        apply ih
        have hu2notB : u2.1 ∉ B := fun hB => u2.2 (Finset.mem_union_left _ hB)
        have hu2y : u2.1 ≠ y := fun h => hu2notB (h ▸ hyB)
        refine ⟨hu2y, ?_⟩
        rcases hpy ⟨u2.1, hu2y⟩ with hE | hA | hR
        · exact hE
        · exact (hu2notB (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2y, hA⟩))).elim
        · exact (hnoERy ⟨u1.1, hu1y⟩ hu1E ⟨u2.1, hu2y⟩ hR h12).elim
    have hmapE_inj : Function.Injective mapE := by
      intro c₁ c₂ hEq
      obtain ⟨u₁, rfl⟩ := c₁.exists_rep
      obtain ⟨u₂, rfl⟩ := c₂.exists_rep
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hEq
      apply SimpleGraph.ConnectedComponent.sound
      have hlift : ∀ (x z : {w : J // w ∉ S}) (q : LS.Walk x z)
          (hx : x.1 ≠ y) (hxE : (⟨x.1, hx⟩ : Vy) ∈ Ey)
          (hz : z.1 ≠ y) (hzE : (⟨z.1, hz⟩ : Vy) ∈ Ey),
          (Ly.induce Ey).Reachable ⟨⟨x.1, hx⟩, hxE⟩ ⟨⟨z.1, hz⟩, hzE⟩ := by
        intro x z q
        induction q with
        | nil => intro _ _ _ _; exact SimpleGraph.Reachable.refl _
        | @cons u1 u2 u3 h12 rest ih =>
          intro hu1y hu1E hu3y hu3E
          obtain ⟨hu2y, hu2E⟩ := hLS_stay_Ey u1 u2 (SimpleGraph.Adj.reachable h12) ⟨hu1y, hu1E⟩
          have h12' : (Ly.induce Ey).Adj ⟨⟨u1.1, hu1y⟩, hu1E⟩ ⟨⟨u2.1, hu2y⟩, hu2E⟩ := h12
          exact h12'.reachable.trans (ih hu2y hu2E hu3y hu3E)
      exact hlift (embE u₁) (embE u₂) p u₁.1.2 u₁.2 u₂.1.2 u₂.2
    have hmapE_odd : ∀ c : Pieces, Odd (mapE c).supp.ncard := by
      intro c
      obtain ⟨u, rfl⟩ := c.exists_rep
      have hsupp : (mapE ((Ly.induce Ey).connectedComponentMk u)).supp =
          embE '' ((Ly.induce Ey).connectedComponentMk u).supp := by
        ext z
        simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_image]
        constructor
        · intro hz
          have hreach : LS.Reachable (embE u) z := SimpleGraph.ConnectedComponent.exact hz.symm
          obtain ⟨hzy, hzE⟩ := hLS_stay_Ey (embE u) z hreach ⟨u.1.2, u.2⟩
          exact ⟨⟨⟨z.1, hzy⟩, hzE⟩, hmapE_inj hz, Subtype.ext rfl⟩
        · rintro ⟨w, hw, rfl⟩
          exact congrArg mapE hw
      change Odd (mapE ((Ly.induce Ey).connectedComponentMk u)).supp.ncard
      have hembE_inj : Function.Injective embE :=
        fun x₁ x₂ h => Subtype.ext (Subtype.ext (congrArg (fun z : {w : J // w ∉ S} => z.1) h))
      rw [hsupp, Set.ncard_image_of_injective _ hembE_inj]
      exact (hcomp_fcy _).1
    -- Now split on whether `b ∈ B` or `b ∉ B` (in which case `b ∈ Ry`!):
    by_cases hbB : b ∈ B
    · have hS_eq : S = B := by
        ext w; simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with h | rfl | rfl <;> assumption, fun h => Or.inl h⟩
      have hS_card : S.card = B.card := congrArg Finset.card hS_eq
      change S.card ≤ oddComponentsCount LS
      rw [hS_card]
      have hsub : Set.range mapE ⊆ {c : LS.ConnectedComponent | Odd c.supp.ncard} := by
        rintro _ ⟨c, rfl⟩; exact hmapE_odd c
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_range_of_injective hmapE_inj, Nat.card_eq_fintype_card, hPieces_card] at hle
      exact hle
    · -- `b ∉ B`, so `b ≠ y`, `b ∉ Ey`, `b ∉ Ay`, hence `b ∈ Ry`!
      have hby : b ≠ y := fun h => hbB (h ▸ hyB)
      have hbRy : (⟨b, hby⟩ : Vy) ∈ Ry := by
        rcases hpy ⟨b, hby⟩ with hE | hA | hR
        · exact (hb_not_Ey hby hE).elim
        · exact (hbB (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hby, hA⟩))).elim
        · exact hR
      have hS_eq : S = insert b B := by
        ext w; simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (hwB | rfl | rfl); exact Or.inr hwB; exact Or.inr haB; exact Or.inl rfl
        · rintro (rfl | hwB); exact Or.inr (Or.inr rfl); exact Or.inl hwB
      have hS_card : S.card = B.card + 1 := by
        rw [hS_eq, Finset.card_insert_of_notMem hbB]
      -- By `one_le_odd_erase_of_perfect`, `(Ly.induce Ry) - ⟨b, hby⟩` has at least one odd component `c_R`!
      -- Every vertex of `Ry \ {b}` lies outside `S`, and no `L`-edge joins `Ey` to `Ry`, so `Ry \ {b}`
      -- is a union of components of `LS` disjoint from `Set.range mapE`!
      have hodd_Ry_minus_b := one_le_odd_erase_of_perfect (Ly.induce Ry) hPM_Ry ⟨⟨b, hby⟩, hbRy⟩
      -- Pick an odd component `cR` of `(Ly.induce Ry).induce {w | w ≠ ⟨⟨b, hby⟩, hbRy⟩}` and map it into `LS`:
      let LRb := (Ly.induce Ry).induce {w : {v : Vy // v ∈ Ry} | w ≠ ⟨⟨b, hby⟩, hbRy⟩}
      have hex_cR : ∃ cR : LRb.ConnectedComponent, Odd cR.supp.ncard := by
        by_contra hall; push Not at hall
        have hempty : {c : LRb.ConnectedComponent | Odd c.supp.ncard} = ∅ := by
          ext c; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          exact Nat.not_odd_iff_even.mpr (hall c)
        unfold oddComponentsCount at hodd_Ry_minus_b
        rw [hempty, Set.ncard_empty] at hodd_Ry_minus_b
        omega
      rcases hex_cR with ⟨cR, hcR_odd⟩
      have hRy_not_S : ∀ w : {w : {v : Vy // v ∈ Ry} // w ≠ ⟨⟨b, hby⟩, hbRy⟩}, w.1.1.1 ∉ S := by
        intro w hwS
        rw [hS_eq] at hwS
        rcases Finset.mem_insert.mp hwS with hEq | hwB
        · exact w.2 (Subtype.ext (Subtype.ext hEq))
        · by_cases hwy : w.1.1.1 = y
          · exact w.1.1.2 hwy
          · have hwA : w.1.1 ∈ Ay := by
              rcases Finset.mem_insert.mp hwB with h | h
              · exact (hwy h).elim
              · exact (Finset.mem_filter.mp h).2.choose_spec
            exact Set.disjoint_left.mp hdy.2.2 hwA w.1.2
      let embR : {w : {v : Vy // v ∈ Ry} // w ≠ ⟨⟨b, hby⟩, hbRy⟩} → {w : J // w ∉ S} :=
        fun w => ⟨w.1.1.1, hRy_not_S w⟩
      let mapR : LRb.ConnectedComponent → LS.ConnectedComponent :=
        SimpleGraph.ConnectedComponent.map ⟨embR, fun h => h⟩
      have hLS_stay_Ry : ∀ (x z : {w : J // w ∉ S}), LS.Reachable x z →
          (∃ hx : x.1 ≠ y, (⟨x.1, hx⟩ : Vy) ∈ Ry) → (∃ hz : z.1 ≠ y, (⟨z.1, hz⟩ : Vy) ∈ Ry) := by
        intro x z hreach
        obtain ⟨p⟩ := hreach
        induction p with
        | nil => exact id
        | @cons u1 u2 u3 h12 _ ih =>
          intro ⟨hu1y, hu1R⟩
          apply ih
          have hu2notB : u2.1 ∉ B := fun hB => u2.2 (Finset.mem_union_left _ hB)
          have hu2y : u2.1 ≠ y := fun h => hu2notB (h ▸ hyB)
          refine ⟨hu2y, ?_⟩
          rcases hpy ⟨u2.1, hu2y⟩ with hE | hA | hR
          · exact (hnoERy ⟨u2.1, hu2y⟩ hE ⟨u1.1, hu1y⟩ hu1R h12.symm).elim
          · exact (hu2notB (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2y, hA⟩))).elim
          · exact hR
      have hmapR_odd : Odd (mapR cR).supp.ncard := by
        obtain ⟨u, rfl⟩ := cR.exists_rep
        have hsupp : (mapR (LRb.connectedComponentMk u)).supp =
            embR '' (LRb.connectedComponentMk u).supp := by
          ext z
          simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_image]
          constructor
          · intro hz
            have hreach : LS.Reachable (embR u) z := SimpleGraph.ConnectedComponent.exact hz.symm
            obtain ⟨hzy, hzR⟩ := hLS_stay_Ry (embR u) z hreach ⟨u.1.1.2, u.1.2⟩
            have hzb : z.1 ≠ b := fun h =>
              z.2 (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h)))
            let z' : {w : {v : Vy // v ∈ Ry} // w ≠ ⟨⟨b, hby⟩, hbRy⟩} :=
              ⟨⟨⟨z.1, hzy⟩, hzR⟩, fun h => hzb (congrArg (fun t => t.1.1) h)⟩
            refine ⟨z', ?_, Subtype.ext rfl⟩
            obtain ⟨p⟩ := hreach
            apply SimpleGraph.ConnectedComponent.sound
            have hlift : ∀ (x w : {v : J // v ∉ S}) (q : LS.Walk x w)
                (hx : x.1 ≠ y) (hxR : (⟨x.1, hx⟩ : Vy) ∈ Ry) (hxb : x.1 ≠ b)
                (hw : w.1 ≠ y) (hwR : (⟨w.1, hw⟩ : Vy) ∈ Ry) (hwb : w.1 ≠ b),
                LRb.Reachable ⟨⟨⟨x.1, hx⟩, hxR⟩, fun h => hxb (congrArg (fun t => t.1.1) h)⟩
                  ⟨⟨⟨w.1, hw⟩, hwR⟩, fun h => hwb (congrArg (fun t => t.1.1) h)⟩ := by
              intro x w q
              induction q with
              | nil => intro _ _ _ _ _ _; exact SimpleGraph.Reachable.refl _
              | @cons u1 u2 u3 h12 rest ih =>
                intro hu1y hu1R hu1b hu3y hu3R hu3b
                obtain ⟨hu2y, hu2R⟩ := hLS_stay_Ry u1 u2 (SimpleGraph.Adj.reachable h12) ⟨hu1y, hu1R⟩
                have hu2b : u2.1 ≠ b := fun h =>
                  u2.2 (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h)))
                have h12' : LRb.Adj
                    ⟨⟨⟨u1.1, hu1y⟩, hu1R⟩, fun h => hu1b (congrArg (fun t => t.1.1) h)⟩
                    ⟨⟨⟨u2.1, hu2y⟩, hu2R⟩, fun h => hu2b (congrArg (fun t => t.1.1) h)⟩ := h12
                exact h12'.reachable.trans (ih hu2y hu2R hu2b hu3y hu3R hu3b)
            exact (hlift (embR u) z p u.1.1.2 u.1.2 (fun h => u.2 (Subtype.ext (Subtype.ext h)))
              hzy hzR hzb).symm
          · rintro ⟨w, hw, rfl⟩
            exact congrArg mapR hw
        change Odd (mapR (LRb.connectedComponentMk u)).supp.ncard
        have hembR_inj : Function.Injective embR :=
          fun x₁ x₂ h => Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : {w : J // w ∉ S} => z.1) h)))
        rw [hsupp, Set.ncard_image_of_injective _ hembR_inj]
        exact hcR_odd
      have hmapR_not_range : mapR cR ∉ Set.range mapE := by
        rintro ⟨cE, hEq⟩
        obtain ⟨uR, rfl⟩ := cR.exists_rep
        obtain ⟨uE, rfl⟩ := cE.exists_rep
        have hreach : LS.Reachable (embE uE) (embR uR) := SimpleGraph.ConnectedComponent.exact hEq
        obtain ⟨_, huRE⟩ := hLS_stay_Ey (embE uE) (embR uR) hreach ⟨uE.1.2, uE.2⟩
        exact Set.disjoint_left.mp hdy.2.1 huRE uR.1.2
      have hsub : insert (mapR cR) (Set.range mapE) ⊆ {c : LS.ConnectedComponent | Odd c.supp.ncard} :=
        Set.insert_subset hmapR_odd (by rintro _ ⟨c, rfl⟩; exact hmapE_odd c)
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_insert_of_notMem hmapR_not_range (Set.toFinite _),
        Set.ncard_range_of_injective hmapE_inj, Nat.card_eq_fintype_card, hPieces_card] at hle
      rw [hS_card]
      exact hle
  have hSD_eq : SD = B ∪ {u, v} := Finset.union_empty _
  rw [hSD_eq]
  rcases hyVC u v huv_supp with huB0 | hvB0
  · exact hmain_uv u v huv_supp huB0
  · have hvu_supp : IsSupportedPair K q v.1 u.1 :=
      ⟨huv_supp.1.symm, let ⟨dir, h1, h2, h3⟩ := huv_supp.2; ⟨dir, h2, h1, h3⟩⟩
    have hpair_comm : ({u, v} : Finset J) = {v, u} := Finset.pair_comm u v
    rw [hpair_comm]
    exact hmain_uv v u hvu_supp hvB0

/-- **Theorem 1.5 (`\label{thm:vcover}`):** Allowed-edge vertex cover criterion implies both
weak and strict component bounds (`StrictComponentBound K C q J`), and holds whenever all
supported pairs in `J` share a common endpoint (or there are none). -/
theorem theorem_1_5_proof (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hCase2 : IsCase2Component K C q J) :
    (SatisfiesVcoverCriterion K q J → StrictComponentBound K C q J) ∧
    ((∃ y ∈ J, ∀ u ∈ J, ∀ v ∈ J, IsSupportedPair K q u v → u = y ∨ v = y) →
      SatisfiesVcoverCriterion K q J ∧ StrictComponentBound K C q J) := by
  have hmain : SatisfiesVcoverCriterion K q J → StrictComponentBound K C q J := by
    intro hVC
    obtain ⟨B, hSp, hBne⟩ := vcover_imp_sparse_barrier hd hK hCase2 hVC
    exact (theorem_1_6_proof hd hK hCase2 hSp).2 (Or.inr (by simpa using hBne))
  refine ⟨hmain, ?_⟩
  rintro ⟨y, hyJ, hy⟩
  have hVC : SatisfiesVcoverCriterion K q J := by
    refine ⟨⟨y, hyJ⟩, fun u v huv => ?_⟩
    rcases hy u.1 u.2 v.1 v.2 huv with hu | hv
    · left; left; exact Subtype.ext hu
    · right; left; exact Subtype.ext hv
  exact ⟨hVC, hmain hVC⟩

end HadwigerCommonVertex.VertexCover
