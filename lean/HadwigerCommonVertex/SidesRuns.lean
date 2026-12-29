-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerCommonVertex.SidesGeom
public import HadwigerCommonVertex.GallaiEdmonds

/-!
# Section 5.2: Side-Partition Selections, Payments, and Lemma 5.3

Formalizes the unified selection rule, upgrading pentagons, full/half payment accounting,
balance identity `eq:sides-bal`, group matching inequality `eq:sides-group`, and Lemma 5.3
(`\label{lem:runs}`) of version 1 of the paper.
-/

open MeasureTheory Set Finset
open scoped Pointwise Classical

@[expose] public section

namespace HadwigerCommonVertex.SidesRuns

open HadwigerCommonVertex.MidpointRoles
open HadwigerCommonVertex.Patches
open HadwigerCommonVertex.GallaiEdmonds
open HadwigerCommonVertex.SidesGeom

variable {d : ℕ}

/-- Bundled side-partition context on an even-order subset `J ⊆ C` with `Q = {q}`.
Note: does NOT require `H[J]` to be connected, so it applies both to Case-2 components `J`
and to disconnected remainders `J \ {a, i}` after dominated-leaf deletion! -/
structure SidePartitionData (K : Set (Fin d → ℝ)) (C : Finset (Fin d → ℝ)) (q : Fin d → ℝ)
    (J : Finset (Fin d → ℝ)) where
  k : ℕ
  part : Fin k → Finset J
  dist : Fin k → Finset J
  valid : IsSidePartition K q J k part dist

/-- Every vertex `v : J` lies in some side `P.part r`. -/
theorem exists_mem_part {K : Set (Fin d → ℝ)} {C : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    {J : Finset (Fin d → ℝ)} (P : SidePartitionData K C q J) (v : J) :
    ∃ r : Fin P.k, v ∈ P.part r := by
  have hv : v ∈ (Finset.univ : Finset J) := Finset.mem_univ v
  rw [← P.valid.2.2.2.1] at hv
  simpa [Finset.mem_biUnion] using hv

/-- Unique side index of `v : J` in a side partition. -/
noncomputable def sideOf {K : Set (Fin d → ℝ)} {C : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    {J : Finset (Fin d → ℝ)} (P : SidePartitionData K C q J) (v : J) : Fin P.k :=
  Classical.choose (exists_mem_part P v)

/-- The local (non-distinguished) vertices of side `r` as a `Finset (Fin d → ℝ)`. -/
noncomputable def localFinset {K : Set (Fin d → ℝ)} {C : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    {J : Finset (Fin d → ℝ)} (P : SidePartitionData K C q J) (r : Fin P.k) :
    Finset (Fin d → ℝ) :=
  (P.part r \ P.dist r).image Subtype.val

/-- Predicate that `v : J` is a distinguished vertex of its side. -/
def isDist {K : Set (Fin d → ℝ)} {C : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    {J : Finset (Fin d → ℝ)} (P : SidePartitionData K C q J) (v : J) : Prop :=
  v ∈ P.dist (sideOf P v)

/-- Predicate that `v : J` is a local (non-distinguished) vertex of its side. -/
def isLocal {K : Set (Fin d → ℝ)} {C : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    {J : Finset (Fin d → ℝ)} (P : SidePartitionData K C q J) (v : J) : Prop :=
  ¬ isDist P v

/-- An arrow `a → b` in `D_J(t)` lies on a directed cycle of `D_J(t)` of length `len`. -/
def onDirectedCycle (K : Set (Fin d → ℝ)) (q : Fin d → ℝ) (J F : Finset (Fin d → ℝ))
    (t a b : Fin d → ℝ) (len : ℕ) : Prop :=
  ∃ f : Fin len → Fin d → ℝ,
    Function.Injective f ∧
    (∀ r : Fin len, shiftArrow K {q} J F t (f r) (f (finSucc r))) ∧
    ∃ r : Fin len, f r = a ∧ f (finSucc r) = b

/-- An arrow `a → b` in `D_J(t)` lies on an odd-order directed path component of `D_J(t)` with
both a predecessor and a successor on the path, and lies wholly inside or wholly outside side `r`. -/
def onConsideredOddPath {K : Set (Fin d → ℝ)} {C : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    {J : Finset (Fin d → ℝ)} (P : SidePartitionData K C q J) (F : Finset (Fin d → ℝ))
    (t : Fin d → ℝ) (rX : Fin P.k) (a b : Fin d → ℝ) : Prop :=
  isSelectableArrow K {q} J F t a b ∧
  (∃ (m : ℕ) (hm : 0 < m) (f : Fin m → Fin d → ℝ),
    Odd m ∧ Function.Injective f ∧
    isPathStart K {q} J F t (f ⟨0, hm⟩) ∧
    isPathEnd K {q} J F t (f ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) ∧
    (∀ i : Fin m, ∀ hi : i.val + 1 < m, shiftArrow K {q} J F t (f i) (f ⟨i.val + 1, hi⟩)) ∧
    ∃ (i : Fin m) (hi : i.val + 1 < m), f i = a ∧ f ⟨i.val + 1, hi⟩ = b) ∧
  ∃ ha : a ∈ J, ∃ hb : b ∈ J,
    (sideOf P ⟨a, ha⟩ = rX ∧ sideOf P ⟨b, hb⟩ = rX) ∨
    (sideOf P ⟨a, ha⟩ ≠ rX ∧ sideOf P ⟨b, hb⟩ ≠ rX)

/-- The unified selection predicate of Section 5.2 for an arrow `(t, a, b)` in `D_J(t)`. -/
def isSidesSelected {K : Set (Fin d → ℝ)} {C : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    {J : Finset (Fin d → ℝ)} (P : SidePartitionData K C q J) (F : Finset (Fin d → ℝ))
    (t a b : Fin d → ℝ) : Prop :=
  t ∈ F ∧ isSelectableArrow K {q} J F t a b ∧
  ∃ ha : a ∈ J, ∃ hb : b ∈ J,
    let D := inactiveSet K {q} J t
    let va : J := ⟨a, ha⟩
    let vb : J := ⟨b, hb⟩
    let considered : Prop :=
      (D.card = 1 ∧ ∃ len ≥ 4, onDirectedCycle K q J F t a b len) ∨
      (D.card = 2 ∧ ∃ rX : Fin P.k,
        (∀ w ∈ D, ∃ hw : w ∈ J, (⟨w, hw⟩ : J) ∈ P.dist rX) ∧
        ((∃ len, Odd len ∧ 3 ≤ len ∧ onDirectedCycle K q J F t a b len ∧
            ∀ w : Fin d → ℝ, (∃ f : Fin len → Fin d → ℝ,
              Function.Injective f ∧ (∀ r, shiftArrow K {q} J F t (f r) (f (finSucc r))) ∧
              (∃ r, f r = a ∧ f (finSucc r) = b) ∧ (∃ r, f r = w)) →
              ∀ hw : w ∈ J, (⟨w, hw⟩ : J) ∉ P.dist rX) ∨
         (∃ len, Even len ∧ 4 ≤ len ∧ onDirectedCycle K q J F t a b len) ∨
         onConsideredOddPath P F t rX a b))
    let edgeRule : Prop :=
      (sideOf P va = sideOf P vb ∧
        ((isLocal P va ∧ isLocal P vb) ∨ (isDist P va ∧ isDist P vb))) ∨
      (sideOf P va = sideOf P vb ∧ isDist P va ∧ isLocal P vb ∧
        ∃ z, z ≠ a ∧ shiftArrow K {q} J F t b z ∧ ∃ hz : z ∈ J, isDist P ⟨z, hz⟩) ∨
      (sideOf P va = sideOf P vb ∧ isLocal P va ∧ isDist P vb ∧
        ∃ x, x ≠ b ∧ shiftArrow K {q} J F t x a ∧ ∃ hx : x ∈ J, isDist P ⟨x, hx⟩) ∨
      (D.card = 1 ∧ sideOf P va = sideOf P vb ∧ (isDist P va ≠ isDist P vb) ∧
        ∃ (len : ℕ) (f : Fin len → Fin d → ℝ),
          Odd len ∧ 3 ≤ len ∧ Function.Injective f ∧
          (∀ r, shiftArrow K {q} J F t (f r) (f (finSucc r))) ∧
          (∃ r, f r = a ∧ f (finSucc r) = b) ∧
          (∀ r, ∃ hr : f r ∈ J, sideOf P ⟨f r, hr⟩ = sideOf P va) ∧
          (Finset.univ.filter (fun r : Fin len => ∃ hr : f r ∈ J, isDist P ⟨f r, hr⟩)).card = 1 ∧
          ∃ E ∈ compVertexSets (unblockedGraph K {q} (localFinset P (sideOf P va))),
            IsEligibleLocalComp K C q (P.dist (sideOf P va)) E ∧
            (isLocal P va → a ∈ E) ∧ (isLocal P vb → b ∈ E)) ∨
      (sideOf P va ≠ sideOf P vb ∧
        ∃ x z, x ≠ b ∧ z ≠ a ∧ shiftArrow K {q} J F t x a ∧ shiftArrow K {q} J F t b z ∧
          ∃ hx : x ∈ J, ∃ hz : z ∈ J, isDist P ⟨x, hx⟩ ∨ isDist P ⟨z, hz⟩)
    considered ∧ edgeRule

/-- The Finset `S(F)` of selected arrows in Section 5.2. -/
noncomputable def sidesSelectedFinset {K : Set (Fin d → ℝ)} {C : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    {J : Finset (Fin d → ℝ)} (P : SidePartitionData K C q J) (F : Finset (Fin d → ℝ)) :
    Finset ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) :=
  (F ×ˢ (J ×ˢ J)).filter (fun e => isSidesSelected P F e.1 e.2.1 e.2.2)

/-- Full payment predicate for a charging arrow `e = (t, a, b) ∈ S(F)` with respect to a fixed
`RolesAssignment` `RA` on `S(F)`:
(a) local-local on an odd cycle where either `E` is ineligible or both flanks are nonadjacent
    distinguished vertices on its side;
(b) ordinary full distinguished-local on an odd cycle whose both flanks are nonadjacent
    distinguished vertices on that same side;
(c) transferring arrow of an upgrading pentagon (crossing upgrade or mixed charge). -/
def isFullTransfer {K : Set (Fin d → ℝ)} {C : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    {J : Finset (Fin d → ℝ)} (P : SidePartitionData K C q J) (F : Finset (Fin d → ℝ))
    (RA : RolesAssignment K {q} J F (sidesSelectedFinset P F))
    (e : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) : Prop :=
  e ∈ sidesSelectedFinset P F ∧
  isTwoVertexPath K {q} J F (RA.termS e) e.2.2 e.2.1 ∧
  ∃ ha : e.2.1 ∈ J, ∃ hb : e.2.2 ∈ J,
    let t := e.1; let a := e.2.1; let b := e.2.2
    let va : J := ⟨a, ha⟩; let vb : J := ⟨b, hb⟩
    (sideOf P va = sideOf P vb ∧ isLocal P va ∧ isLocal P vb ∧
      (∃ len, Odd len ∧ 3 ≤ len ∧ onDirectedCycle K q J F t a b len) ∧
      ((∃ E ∈ compVertexSets (unblockedGraph K {q} (localFinset P (sideOf P va))),
          a ∈ E ∧ ¬ IsEligibleLocalComp K C q (P.dist (sideOf P va)) E) ∨
       (∃ x z, x ≠ b ∧ z ≠ a ∧ shiftArrow K {q} J F t x a ∧ shiftArrow K {q} J F t b z ∧
          ∃ hx : x ∈ J, ∃ hz : z ∈ J,
            sideOf P ⟨x, hx⟩ = sideOf P va ∧ isDist P ⟨x, hx⟩ ∧
            sideOf P ⟨z, hz⟩ = sideOf P va ∧ isDist P ⟨z, hz⟩ ∧
            ¬ AreCompatible K x z))) ∨
    (sideOf P va = sideOf P vb ∧ (isDist P va ≠ isDist P vb) ∧
      (∃ len, Odd len ∧ 3 ≤ len ∧ onDirectedCycle K q J F t a b len) ∧
      (∃ x z, x ≠ b ∧ z ≠ a ∧ shiftArrow K {q} J F t x a ∧ shiftArrow K {q} J F t b z ∧
        ∃ hx : x ∈ J, ∃ hz : z ∈ J,
          sideOf P ⟨x, hx⟩ = sideOf P va ∧ isDist P ⟨x, hx⟩ ∧
          sideOf P ⟨z, hz⟩ = sideOf P va ∧ isDist P ⟨z, hz⟩ ∧
          ¬ AreCompatible K x z)) ∨
    (let D := inactiveSet K {q} J t;
      D.card = 2 ∧
      ∃ (rX : Fin P.k) (y z : Fin d → ℝ),
        D = {y, z} ∧ y ≠ z ∧
        (∃ hy : y ∈ J, (⟨y, hy⟩ : J) ∈ P.dist rX) ∧
        (∃ hz : z ∈ J, (⟨z, hz⟩ : J) ∈ P.dist rX) ∧
        ∃ (p0 p1 p2 : Fin d → ℝ),
          Function.Injective ![p0, p1, p2, a, b] ∧
          shiftArrow K {q} J F t p0 p1 ∧ shiftArrow K {q} J F t p1 p2 ∧
          shiftArrow K {q} J F t p2 a ∧ shiftArrow K {q} J F t a b ∧
          shiftArrow K {q} J F t b p0 ∧
          (∀ w ∈ ({p0, p1, p2, a, b} : Finset (Fin d → ℝ)),
            ∃ hw : w ∈ J, sideOf P ⟨w, hw⟩ ≠ rX) ∧
          (t, b, p0) ∈ sidesSelectedFinset P F ∧ (t, p0, p1) ∈ sidesSelectedFinset P F ∧
          (t, p1, p2) ∈ sidesSelectedFinset P F ∧ (t, p2, a) ∈ sidesSelectedFinset P F ∧
          ¬ isTwoVertexPath K {q} J F (RA.termS (t, b, p0)) p0 b ∧
          ¬ isTwoVertexPath K {q} J F (RA.termS (t, p0, p1)) p1 p0 ∧
          ¬ isTwoVertexPath K {q} J F (RA.termS (t, p1, p2)) p2 p1 ∧
          ¬ isTwoVertexPath K {q} J F (RA.termS (t, p2, a)) a p2 ∧
          RA.extRole (t, b, p0) = (y, false) ∧ RA.extRole (t, p0, p1) = (y, true) ∧
          RA.extRole (t, p1, p2) = (z, false) ∧ RA.extRole (t, p2, a) = (z, true))

/-- Balance `Δ(t) = g(t) - d(t) + (T(t) + T₁(t) + I(t)) / 2` in half-units at `t ∈ F`. -/
noncomputable def sidesBalance {K : Set (Fin d → ℝ)} {C : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    {J : Finset (Fin d → ℝ)} (P : SidePartitionData K C q J) (F : Finset (Fin d → ℝ))
    (RA : RolesAssignment K {q} J F (sidesSelectedFinset P F)) (t : Fin d → ℝ) : ℝ :=
  let S := sidesSelectedFinset P F
  let d_t := (inactiveSet K {q} J t).card
  let chargedAt_t := (S.filter (fun e =>
    RA.termS e = t ∧ isTwoVertexPath K {q} J F t e.2.2 e.2.1)).card
  let g_t := numDirectedPaths K {q} J F t - chargedAt_t
  let T_t := (S.filter (fun e =>
    e.1 = t ∧ isTwoVertexPath K {q} J F (RA.termS e) e.2.2 e.2.1)).card
  let T1_t := (S.filter (fun e => e.1 = t ∧ isFullTransfer P F RA e)).card
  let I_t := (S.filter (fun e =>
    RA.termS e = t ∧ isTwoVertexPath K {q} J F t e.2.2 e.2.1 ∧ ¬ isFullTransfer P F RA e)).card
  (g_t : ℝ) - (d_t : ℝ) + ((T_t : ℝ) + (T1_t : ℝ) + (I_t : ℝ)) / 2

private theorem restricted_triangle_free {K : Set (Fin d → ℝ)}
    {C J : Finset (Fin d → ℝ)} (hJC : J ⊆ C)
    (hTF : IsTriangleFree (compatGraph K C)) :
    IsTriangleFree (compatGraph K J) := by
  intro a b c hab hbc hac
  exact hTF ⟨a.1, hJC a.2⟩ ⟨b.1, hJC b.2⟩ ⟨c.1, hJC c.2⟩ hab hbc hac

private theorem restricted_active_outputs {K : Set (Fin d → ℝ)}
    {C J : Finset (Fin d → ℝ)} (q : Fin d → ℝ)
    (F : Finset (Fin d → ℝ)) (hJC : J ⊆ C) :
    activeOutputs K C q J F = activeOutputsGen K {q} J F := by
  have hact (p : (Fin d → ℝ) × (Fin d → ℝ)) (hp : p ∈ F ×ˢ J) :
      p.2 ∈ activeSet K {q} C p.1 ↔ p.2 ∈ activeSet K {q} J p.1 := by
    have hj : p.2 ∈ J := (Finset.mem_product.mp hp).2
    have hc : p.2 ∈ C := hJC hj
    simp [activeSet, inactiveSet, hj, hc]
  ext x
  simp only [activeOutputs, activeOutputsGen, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨p, ⟨hp, ha⟩, he⟩
    exact ⟨p, ⟨hp, (hact p hp).mp ha⟩, he⟩
  · rintro ⟨p, ⟨hp, ha⟩, he⟩
    exact ⟨p, ⟨hp, (hact p hp).mpr ha⟩, he⟩

private theorem sum_filter_fibers {α β : Type*} [DecidableEq β]
    (S : Finset α) (F : Finset β) (f : α → β)
    (p : α → Prop) [DecidablePred p] (hf : ∀ e ∈ S, f e ∈ F) :
    (∑ t ∈ F, ((S.filter (fun e => f e = t ∧ p e)).card : ℝ)) =
      ((S.filter p).card : ℝ) := by
  classical
  calc
    _ = ∑ t ∈ F, ∑ e ∈ S.filter p, if f e = t then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_filter]
      have he :
          (S.filter p).filter (fun e => f e = t) =
          S.filter (fun e => f e = t ∧ p e) := by
        ext e
        simp only [Finset.mem_filter]
        tauto
      rw [he]
      simp
    _ = ∑ e ∈ S.filter p, ∑ t ∈ F, if f e = t then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ _e ∈ S.filter p, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun e he => ?_
      have h := hf e (Finset.mem_filter.mp he).1
      simp [h]
    _ = _ := by simp

private theorem full_half_card {α : Type*} (S : Finset α)
    (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    (hqp : ∀ e, q e → p e) :
    ((S.filter q).card : ℝ) +
      ((S.filter (fun e => p e ∧ ¬ q e)).card : ℝ) =
      ((S.filter p).card : ℝ) := by
  classical
  have hd : Disjoint (S.filter q) (S.filter (fun e => p e ∧ ¬ q e)) := by
    refine Finset.disjoint_left.mpr ?_
    intro e he he'
    exact (Finset.mem_filter.mp he').2.2 (Finset.mem_filter.mp he).2
  have hu :
      S.filter q ∪ S.filter (fun e => p e ∧ ¬ q e) = S.filter p := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    have h := hqp e
    tauto
  have h := Finset.card_union_of_disjoint hd
  rw [hu] at h
  exact_mod_cast h.symm

set_option maxHeartbeats 1600000 in
/-- **Equation `eq:sides-bal`:** Summing `sidesBalance` over `F` equals
`2 * |A_J(F)| - |J| * |F|`, and at each `t ∈ F`, `T(t) ≥ L(t) - 2(d(t) + g(t))`. -/
theorem sidesBalance_sum_eq (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqC : q ∉ C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hJC : J ⊆ C)
    (P : SidePartitionData K C q J)
    (F : Finset (Fin d → ℝ)) (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (RA : RolesAssignment K {q} J F (sidesSelectedFinset P F)) :
    (∑ t ∈ F, sidesBalance P F RA t) =
      2 * ((activeOutputs K C q J F).card : ℝ) - (J.card : ℝ) * (F.card : ℝ) := by
  classical
  have hQ : (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K := by
    intro x hx
    have hxq : x = q := Finset.mem_singleton.mp hx
    exact hxq.symm ▸ hq
  have hJ : (J : Set (Fin d → ℝ)) ⊆ frontier K := fun _ hx => hC (hJC hx)
  have hdis : Disjoint ({q} : Finset (Fin d → ℝ)) J := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hxJ
    have hxq := Finset.mem_singleton.mp hx
    subst x
    exact hqC (hJC hxJ)
  have hTFJ := restricted_triangle_free hJC hTF
  have hdig := lemma_midpoint_digraph hd hK hQ hJ hdis hTFJ hF
  have hout := hdig.2.2.2.2.1
  have hcount :
      2 * ((activeOutputs K C q J F).card : ℝ) =
        ∑ t ∈ F, ((J.card : ℝ) - ((inactiveSet K {q} J t).card : ℝ) +
          (numDirectedPaths K {q} J F t : ℝ)) := by
    rw [restricted_active_outputs q F hJC]
    have h := congrArg (fun n : ℕ => (n : ℝ))
      (two_mul_activeOutputs_eq hd hK hQ hJ hdis hTFJ hF)
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_add] at h
    rw [h]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hsub : inactiveSet K {q} J t ⊆ J := Finset.filter_subset _ _
    have he : activeSet K {q} J t = J \ inactiveSet K {q} J t := by
      ext i
      simp only [activeSet, Finset.mem_sdiff]
    rw [he, Finset.card_sdiff_of_subset hsub,
      Nat.cast_sub (Finset.card_le_card hsub)]
  let S := sidesSelectedFinset P F
  let charge := fun e : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) =>
    isTwoVertexPath K {q} J F (RA.termS e) e.2.2 e.2.1
  let full := isFullTransfer P F RA
  let A := fun t => S.filter (fun e =>
    RA.termS e = t ∧ isTwoVertexPath K {q} J F t e.2.2 e.2.1)
  let T := fun t => S.filter (fun e => e.1 = t ∧ charge e)
  let T1 := fun t => S.filter (fun e => e.1 = t ∧ full e)
  let I := fun t => S.filter (fun e =>
    RA.termS e = t ∧ isTwoVertexPath K {q} J F t e.2.2 e.2.1 ∧ ¬ full e)
  have hterm : ∀ e ∈ S, RA.termS e ∈ F := fun e he => (RA.term_spec e he).2.1
  have hsrc : ∀ e ∈ S, e.1 ∈ F := by
    intro e he
    exact (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
  have hA : (∑ t ∈ F, ((A t).card : ℝ)) = ((S.filter charge).card : ℝ) := by
    rw [← sum_filter_fibers S F RA.termS charge hterm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have he : A t = S.filter (fun e => RA.termS e = t ∧ charge e) := by
      apply Finset.filter_congr
      intro e _
      by_cases h : RA.termS e = t <;> simp [charge, h]
    rw [he]
  have hT : (∑ t ∈ F, ((T t).card : ℝ)) = ((S.filter charge).card : ℝ) :=
    sum_filter_fibers S F (fun e => e.1) charge hsrc
  have hT1 : (∑ t ∈ F, ((T1 t).card : ℝ)) = ((S.filter full).card : ℝ) :=
    sum_filter_fibers S F (fun e => e.1) full hsrc
  have hI : (∑ t ∈ F, ((I t).card : ℝ)) =
      ((S.filter (fun e => charge e ∧ ¬ full e)).card : ℝ) := by
    rw [← sum_filter_fibers S F RA.termS (fun e => charge e ∧ ¬ full e) hterm]
    refine Finset.sum_congr rfl fun t _ => ?_
    have he : I t = S.filter (fun e => RA.termS e = t ∧ charge e ∧ ¬ full e) := by
      apply Finset.filter_congr
      intro e _
      by_cases h : RA.termS e = t <;> simp [charge, h]
    rw [he]
  have hsplit := full_half_card S charge full (fun _ he => he.2.1)
  have hbound (t : Fin d → ℝ) (ht : t ∈ F) :
      (A t).card ≤ numDirectedPaths K {q} J F t := by
    unfold numDirectedPaths
    refine Finset.card_le_card_of_injOn (fun e => e.2.2) ?_ ?_
    · intro e he
      have he' := (Finset.mem_filter.mp he).2.2
      have ha := he'.1.2.1
      exact Finset.mem_filter.mpr ⟨ha, ha, he'.2.1⟩
    · intro e₁ he₁ e₂ he₂ heq
      obtain ⟨hs₁, ht₁, hp₁⟩ := Finset.mem_filter.mp he₁
      obtain ⟨hs₂, ht₂, hp₂⟩ := Finset.mem_filter.mp he₂
      have hb : e₁.2.2 = e₂.2.2 := heq
      have ha : e₁.2.1 = e₂.2.1 := by
        apply hout t ht e₁.2.2 e₁.2.1 e₂.2.1 hp₁.1
        rw [hb]
        exact hp₂.1
      apply RA.charge_inj e₁ hs₁ e₂ hs₂
      · rw [ht₁]
        exact hp₁
      · rw [ht₂]
        exact hp₂
      · exact ht₁.trans ht₂.symm
      · exact hb
      · exact ha
  have hpoint (t : Fin d → ℝ) (ht : t ∈ F) :
      sidesBalance P F RA t =
        ((numDirectedPaths K {q} J F t : ℝ) - ((A t).card : ℝ)) -
          ((inactiveSet K {q} J t).card : ℝ) +
          (((T t).card : ℝ) + ((T1 t).card : ℝ) + ((I t).card : ℝ)) / 2 := by
    change (((numDirectedPaths K {q} J F t - (A t).card : ℕ) : ℝ) -
      ((inactiveSet K {q} J t).card : ℝ) +
      (((T t).card : ℝ) + ((T1 t).card : ℝ) + ((I t).card : ℝ)) / 2) = _
    rw [Nat.cast_sub (hbound t ht)]
  rw [Finset.sum_congr rfl hpoint]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul] at hcount
  simp only [div_eq_mul_inv, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  rw [hA, hT, hT1, hI, ← div_eq_mul_inv]
  linarith only [hcount, hsplit]

section MatchingGroups

private def groupHit {V : Type*} (M : Finset (Sym2 V)) (B : Finset V) (w : V) : Prop :=
  (w ∈ B ∧ ¬ matchingSaturates M w) ∨ ∃ u ∈ B, s(u, w) ∈ M

private theorem edge_repr_at {V : Type*} (e : Sym2 V) (x : V) (hx : x ∈ e) :
    ∃ y, e = s(x, y) := by
  revert hx
  refine Sym2.inductionOn e ?_
  intro a b hx
  rcases Sym2.mem_iff.mp hx with h | h
  · subst x
    exact ⟨b, rfl⟩
  · subst x
    exact ⟨a, by rw [Sym2.eq_swap]⟩

private theorem matching_hit_unique {V : Type*} {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : IsGraphMatching G M)
    {B B' : Finset V} {w : V}
    (h : groupHit M B w) (h' : groupHit M B' w) :
    ∃ u, u ∈ B ∧ u ∈ B' := by
  rcases h with ⟨hw, hn⟩ | ⟨u, hu, he⟩
  · rcases h' with ⟨hw', _⟩ | ⟨v, _, he'⟩
    · exact ⟨w, hw, hw'⟩
    · exact (hn ⟨s(v,w), he', by simp⟩).elim
  · rcases h' with ⟨_, hn⟩ | ⟨v, hv, he'⟩
    · exact (hn ⟨s(u,w), he, by simp⟩).elim
    · have heq : s(u,w) = s(v,w) := by
        by_contra hne
        exact hM.2 _ he _ he' hne w (by simp) (by simp)
      have hu' : u ∈ s(v,w) := by
        rw [← heq]
        simp
      have hadj : G.Adj u w := hM.1 _ he
      have huv : u = v := (Sym2.mem_iff.mp hu').resolve_right hadj.ne
      subst v
      exact ⟨u, hu, hv⟩

private theorem odd_group_hit {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsGraphMatching G M)
    (S B : Finset V) (hodd : Odd B.card)
    (hout : ∀ x ∈ B, x ∉ S)
    (hclosed : ∀ x ∈ B, ∀ y, y ∉ S → G.Adj x y → y ∈ B) :
    ∃ w, ((¬ matchingSaturates M w ∧ w ∉ S) ∨
      (matchingSaturates M w ∧ w ∈ S)) ∧ groupHit M B w := by
  classical
  by_contra h
  let ends := fun e : Sym2 V => Finset.univ.filter (fun x : V => x ∈ e)
  let N := M.filter (fun e => ends e ⊆ B)
  have hends (a b : V) : ends s(a,b) = {a,b} := by
    ext x
    simp [ends, Sym2.mem_iff]
  have hNsub : N ⊆ M := Finset.filter_subset _ _
  have hcover : N.biUnion ends = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp he).2 hxe
    · intro hx
      have hsat : matchingSaturates M x := by
        by_contra hn
        exact h ⟨x, Or.inl ⟨hn, hout x hx⟩, Or.inl ⟨hx, hn⟩⟩
      obtain ⟨e, he, hxe⟩ := hsat
      obtain ⟨y, rfl⟩ := edge_repr_at e x hxe
      have hyS : y ∉ S := by
        intro hy
        exact h ⟨y, Or.inr ⟨⟨s(x,y), he, by simp⟩, hy⟩,
          Or.inr ⟨x, hx, he⟩⟩
      have hadj : G.Adj x y := hM.1 _ he
      have hy := hclosed x hx y hyS hadj
      have hsub : ends s(x,y) ⊆ B := by
        rw [hends]
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hy
      exact Finset.mem_biUnion.mpr
        ⟨s(x,y), Finset.mem_filter.mpr ⟨he, hsub⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxe⟩⟩
  have hpair : (N : Set (Sym2 V)).PairwiseDisjoint ends := by
    intro e he e' he' hne
    refine Finset.disjoint_left.mpr ?_
    intro v hv hv'
    exact hM.2 e (hNsub he) e' (hNsub he') hne v
      (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hv').2
  have htwo (e : Sym2 V) : e ∈ N → (ends e).card = 2 := by
    refine Sym2.inductionOn e ?_
    intro a b he
    have hadj : G.Adj a b := hM.1 _ (hNsub he)
    rw [hends]
    simp [hadj.ne]
  have hc : B.card = N.card * 2 := by
    calc
      B.card = (N.biUnion ends).card := congrArg Finset.card hcover.symm
      _ = ∑ e ∈ N, (ends e).card := Finset.card_biUnion hpair
      _ = ∑ _e ∈ N, 2 := Finset.sum_congr rfl htwo
      _ = N.card * 2 := by simp
  obtain ⟨k, hk⟩ := hodd
  omega

private theorem lift_card {V : Type*} [Fintype V] [DecidableEq V]
    (D B : Finset V) (h : ∀ x ∈ B, x ∉ D) :
    (Finset.univ.filter (fun w : {v : V // v ∉ D} => w.1 ∈ B)).card = B.card := by
  classical
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw
    exact (Finset.mem_filter.mp hw).2
  · intro w _ w' _ he
    exact Subtype.ext he
  · intro x hx
    exact ⟨⟨x, h x hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

set_option maxHeartbeats 1200000 in
private theorem group_capacity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S D : Finset V) (hDS : D ⊆ S)
    {M : Finset (Sym2 {v : V // v ∉ D})}
    (hM : IsGraphMatching (G.induce {v : V | v ∉ D}) M)
    {ι : Type*} (B : ι → Finset V) (X : Finset V)
    (hodd : ∀ i, Odd (B i).card)
    (hout : ∀ i, ∀ x ∈ B i, x ∉ S)
    (hclosed : ∀ i, ∀ x ∈ B i, ∀ y, y ∉ S → G.Adj x y → y ∈ B i)
    (hdis : ∀ i j, ∀ x ∈ B i, x ∈ B j → i = j)
    (hXout : ∀ x ∈ X, x ∉ S)
    (hXclosed : ∀ x ∈ X, ∀ y, y ∉ S → G.Adj x y → y ∈ X)
    (hXdis : ∀ i, ∀ x ∈ B i, x ∉ X) :
    Nat.card ι + (if Odd X.card then 1 else 0) + D.card +
      (Finset.univ.filter (fun w : {v : V // v ∉ D} =>
        ¬ matchingSaturates M w ∧ w.1 ∈ S)).card ≤
      S.card + (Finset.univ.filter (fun w : {v : V // v ∉ D} =>
        ¬ matchingSaturates M w ∧ w.1 ∉ S)).card := by
  classical
  let W := {v : V // v ∉ D}
  let L := fun U : Finset V => Finset.univ.filter (fun w : W => w.1 ∈ U)
  let O := Finset.univ.filter (fun w : W => ¬ matchingSaturates M w ∧ w.1 ∉ S)
  let A := Finset.univ.filter (fun w : W => ¬ matchingSaturates M w ∧ w.1 ∈ S)
  let Z := Finset.univ.filter (fun w : W => matchingSaturates M w ∧ w.1 ∈ S)
  let R := O ∪ Z
  have hL (U : Finset V) (w : W) : w ∈ L U ↔ w.1 ∈ U := by
    simp [L]
  have hR (w : W) : w ∈ R ↔
      (¬ matchingSaturates M w ∧ w ∉ L S) ∨
      (matchingSaturates M w ∧ w ∈ L S) := by
    simp [R, O, Z, L]
  have hls : (L S).card + D.card = S.card := by
    have he : L S = L (S \ D) := by
      ext w
      simp [L, w.2]
    have hc : (L (S \ D)).card = (S \ D).card :=
      lift_card D (S \ D) (fun _ hx => (Finset.mem_sdiff.mp hx).2)
    rw [he, hc, Finset.card_sdiff_of_subset hDS]
    exact Nat.sub_add_cancel (Finset.card_le_card hDS)
  have hza : Z.card + A.card = (L S).card := by
    have hd : Disjoint Z A := by
      refine Finset.disjoint_left.mpr ?_
      intro w hw hw'
      exact (Finset.mem_filter.mp hw').2.1 (Finset.mem_filter.mp hw).2.1
    have he : Z ∪ A = L S := by
      ext w
      by_cases hs : matchingSaturates M w <;> simp [Z, A, L, hs]
    rw [← Finset.card_union_of_disjoint hd, he]
  have hr : R.card ≤ O.card + Z.card := Finset.card_union_le _ _
  have hit (U : Finset V) (hu : Odd U.card)
      (ho : ∀ x ∈ U, x ∉ S)
      (hc : ∀ x ∈ U, ∀ y, y ∉ S → G.Adj x y → y ∈ U) :
      ∃ w ∈ R, groupHit M (L U) w := by
    have hcard : (L U).card = U.card :=
      lift_card D U (fun x hx hxd => ho x hx (hDS hxd))
    have hu' : Odd (L U).card := by rw [hcard]; exact hu
    have ho' : ∀ w ∈ L U, w ∉ L S := by
      intro w hw hws
      exact ho w.1 ((hL U w).mp hw) ((hL S w).mp hws)
    have hc' : ∀ w ∈ L U, ∀ z, z ∉ L S →
        (G.induce {v : V | v ∉ D}).Adj w z → z ∈ L U := by
      intro w hw z hz hadj
      apply (hL U z).mpr
      exact hc w.1 ((hL U w).mp hw) z.1
        (fun hzs => hz ((hL S z).mpr hzs)) hadj
    obtain ⟨w, hw, hh⟩ := odd_group_hit hM (L S) (L U) hu' ho' hc'
    exact ⟨w, (hR w).mpr hw, hh⟩
  let R' := R.filter (fun w => ¬ groupHit M (L X) w)
  have hit' (i : ι) : ∃ w ∈ R', groupHit M (L (B i)) w := by
    obtain ⟨w, hw, hh⟩ := hit (B i) (hodd i) (hout i) (hclosed i)
    refine ⟨w, Finset.mem_filter.mpr ⟨hw, ?_⟩, hh⟩
    intro hx
    obtain ⟨u, hu, hu'⟩ := matching_hit_unique hM hh hx
    exact hXdis i u.1 ((hL (B i) u).mp hu) ((hL X u).mp hu')
  choose f hf hfhit using hit'
  let g : ι → ↥R' := fun i => ⟨f i, hf i⟩
  have hginj : Function.Injective g := by
    intro i j hij
    have he : f i = f j := congrArg Subtype.val hij
    have hh := hfhit i
    rw [he] at hh
    obtain ⟨u, hu, hu'⟩ := matching_hit_unique hM hh (hfhit j)
    exact hdis i j u.1 ((hL (B i) u).mp hu) ((hL (B j) u).mp hu')
  have hi : Nat.card ι ≤ R'.card := by
    letI : Finite ι := Finite.of_injective g hginj
    letI : Fintype ι := Fintype.ofFinite ι
    rw [Nat.card_eq_fintype_card]
    simpa using Fintype.card_le_of_injective g hginj
  have hreserve : Nat.card ι + (if Odd X.card then 1 else 0) ≤ R.card := by
    by_cases hx : Odd X.card
    · rw [if_pos hx]
      obtain ⟨w, hw, hh⟩ := hit X hx hXout hXclosed
      have hlt : R'.card < R.card := by
        apply Finset.card_lt_card
        refine ⟨Finset.filter_subset _ _, ?_⟩
        intro hsub
        exact (Finset.mem_filter.mp (hsub hw)).2 hh
      omega
    · rw [if_neg hx, Nat.add_zero]
      exact hi.trans (Finset.card_le_card (Finset.filter_subset _ _))
  change Nat.card ι + (if Odd X.card then 1 else 0) + D.card + A.card ≤
    S.card + O.card
  omega

end MatchingGroups

set_option maxHeartbeats 1600000 in
/-- **Equation `eq:sides-group`:** Group matching inequality at `d = 2` (`D ⊆ S_X`):
any matching `M` of `H[W_J(t)]` leaving `e` unmatched vertices outside `S_X` and `a` inside
`S_X` satisfies `e ≥ a + 2`. -/
theorem sides_group_matching_ineq (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hJC : J ⊆ C) (hEven : Even J.card)
    (P : SidePartitionData K C q J)
    (rX : Fin P.k) {D : Finset J} (hDcard : D.card = 2) (hDsub : D ⊆ P.dist rX)
    {M : Finset (Sym2 {w : J // w ∉ D})}
    (hM : IsGraphMatching ((unblockedGraph K {q} J).induce {w : J | w ∉ D}) M) :
    let unsatOut := (Finset.univ.filter (fun w : {w : J // w ∉ D} =>
      ¬ matchingSaturates M w ∧ w.1 ∉ P.dist rX)).card
    let unsatIn := (Finset.univ.filter (fun w : {w : J // w ∉ D} =>
      ¬ matchingSaturates M w ∧ w.1 ∈ P.dist rX)).card
    unsatIn + 2 ≤ unsatOut := by
  classical
  let H := unblockedGraph K {q} J
  let A := P.part rX
  let S := P.dist rX
  let X := (Finset.univ : Finset J) \ A
  let L := H.induce {w : J | w ∈ A \ S}
  let I := {c : L.ConnectedComponent // Odd c.supp.ncard}
  let B := fun c : I =>
    (Finset.univ : Finset ↥c.1.supp).image (fun u => u.1.1)
  have hsub : S ⊆ A := P.valid.2.2.2.2.1 rX
  have hcross := P.valid.2.2.2.2.2.1
  have hstay (u : J) (hu : u ∈ A \ S) (v : J) (hv : v ∉ S)
      (hadj : H.Adj u v) : v ∈ A \ S := by
    refine Finset.mem_sdiff.mpr ⟨?_, hv⟩
    obtain ⟨r, hr⟩ := exists_mem_part P v
    by_cases he : rX = r
    · subst r
      exact hr
    · have hdist := hcross rX r he u (Finset.mem_sdiff.mp hu).1 v hr hadj
      exact ((Finset.mem_sdiff.mp hu).2 hdist.1).elim
  have hmem (c : I) (x : J) :
      x ∈ B c ↔ ∃ hx : x ∈ A \ S, L.connectedComponentMk ⟨x, hx⟩ = c.1 := by
    constructor
    · intro hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨u.1.2, u.2⟩
    · rintro ⟨hx, he⟩
      have hs : (⟨x, hx⟩ : {w : J | w ∈ A \ S}) ∈ c.1.supp := he
      exact Finset.mem_image.mpr
        ⟨⟨⟨x, hx⟩, hs⟩, Finset.mem_univ _, rfl⟩
  have hodd (c : I) : Odd (B c).card := by
    have hinj : Function.Injective (fun u : ↥c.1.supp => u.1.1) := by
      intro u v he
      exact Subtype.ext (Subtype.ext he)
    have hc : (B c).card = c.1.supp.ncard := by
      unfold B
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
        ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    rw [hc]
    exact c.2
  have hout (c : I) (x : J) (hx : x ∈ B c) : x ∉ S := by
    obtain ⟨hx', _⟩ := (hmem c x).mp hx
    exact (Finset.mem_sdiff.mp hx').2
  have hclosed (c : I) (u : J) (hu : u ∈ B c) (v : J)
      (hv : v ∉ S) (hadj : H.Adj u v) : v ∈ B c := by
    obtain ⟨hu', he⟩ := (hmem c u).mp hu
    have hv' := hstay u hu' v hv hadj
    have ha : L.Adj ⟨u, hu'⟩ ⟨v, hv'⟩ := hadj
    have he' : L.connectedComponentMk ⟨u, hu'⟩ =
        L.connectedComponentMk ⟨v, hv'⟩ :=
      SimpleGraph.ConnectedComponent.sound ha.reachable
    exact (hmem c v).mpr ⟨hv', he'.symm.trans he⟩
  have hdis (c c' : I) (x : J) (hx : x ∈ B c) (hx' : x ∈ B c') : c = c' := by
    obtain ⟨_, he⟩ := (hmem c x).mp hx
    obtain ⟨_, he'⟩ := (hmem c' x).mp hx'
    exact Subtype.ext (he.symm.trans he')
  have hXout (x : J) (hx : x ∈ X) : x ∉ S :=
    fun hs => (Finset.mem_sdiff.mp hx).2 (hsub hs)
  have hXclosed (u : J) (hu : u ∈ X) (v : J) (hv : v ∉ S)
      (hadj : H.Adj u v) : v ∈ X := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro hva
    have hu' := hstay v (Finset.mem_sdiff.mpr ⟨hva, hv⟩) u
      (hXout u hu) hadj.symm
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hu').1
  have hXdis (c : I) (x : J) (hx : x ∈ B c) : x ∉ X := by
    obtain ⟨hx', _⟩ := (hmem c x).mp hx
    intro hxX
    exact (Finset.mem_sdiff.mp hxX).2 (Finset.mem_sdiff.mp hx').1
  have hcap := group_capacity H S D hDsub hM B X hodd hout hclosed hdis
    hXout hXclosed hXdis
  have hnum : Nat.card I = oddComponentsCount L := by
    exact Nat.card_coe_set_eq {c : L.ConnectedComponent | Odd c.supp.ncard}
  have hpart :
      if Odd A.card then oddComponentsCount L + 1 = S.card
      else oddComponentsCount L = S.card := by
    have hp := P.valid.2.2.2.2.2.2.2 rX
    let statement (dec : DecidableEq (Fin d → ℝ)) : Prop :=
      letI : DecidableEq (Fin d → ℝ) := dec
      let G := H.induce {w : J | w ∈ A \ S}
      if Odd A.card then oddComponentsCount G + 1 = S.card
      else oddComponentsCount G = S.card
    have he : (inferInstance : DecidableEq (Fin d → ℝ)) =
        (fun x y => Classical.propDecidable (x = y)) :=
      Subsingleton.elim _ _
    change statement (inferInstance : DecidableEq (Fin d → ℝ))
    rw [he]
    exact hp
  have hcard : X.card + A.card = J.card := by
    have hsu : A ⊆ (Finset.univ : Finset J) := Finset.subset_univ _
    change ((Finset.univ : Finset J) \ A).card + A.card = J.card
    rw [Finset.card_sdiff_of_subset hsu, Nat.sub_add_cancel (Finset.card_le_card hsu)]
    simp
  have hgroups : S.card ≤ Nat.card I + (if Odd X.card then 1 else 0) := by
    by_cases ha : Odd A.card
    · rw [if_pos ha] at hpart
      have hx : Odd X.card := by
        obtain ⟨a, ha'⟩ := ha
        obtain ⟨j, hj⟩ := hEven
        exact ⟨X.card / 2, by omega⟩
      rw [if_pos hx]
      omega
    · rw [if_neg ha] at hpart
      omega
  dsimp only
  change (Finset.univ.filter (fun w : {w : J // w ∉ D} =>
      ¬ matchingSaturates M w ∧ w.1 ∈ S)).card + 2 ≤
    (Finset.univ.filter (fun w : {w : J // w ∉ D} =>
      ¬ matchingSaturates M w ∧ w.1 ∉ S)).card
  omega

section CyclicCounting

private theorem succ_value {n : ℕ} (i : Fin n) :
    (finSucc i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  change (i.val + 1) % n = _
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · have h : i.val + 1 = n := by omega
    rw [h, Nat.mod_self]

private theorem pred_succ {n : ℕ} (i : Fin n) :
    finPred (finSucc i) = i := by
  apply Fin.ext
  change ((i.val + 1) % n + n - 1) % n = i.val
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h, show i.val + 1 + n - 1 = i.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have he : i.val + 1 = n := by omega
    rw [he, Nat.mod_self, zero_add, show n - 1 = i.val by omega,
      Nat.mod_eq_of_lt i.isLt]

private theorem succ_pred {n : ℕ} (i : Fin n) :
    finSucc (finPred i) = i := by
  have hinj : Function.Injective (@finSucc n) := by
    intro a b he
    have h := congrArg (@finPred n) he
    rwa [pred_succ, pred_succ] at h
  have hsur : Function.Surjective (@finSucc n) :=
    Finite.injective_iff_surjective.mp hinj
  obtain ⟨j, rfl⟩ := hsur i
  rw [pred_succ]

private theorem succ_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    finSucc i ≠ i := by
  intro he
  have h := succ_value i
  rw [he] at h
  split at h <;> omega

private theorem succ_succ_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finSucc (finSucc i) ≠ i := by
  intro he
  have h := succ_value i
  have h' := succ_value (finSucc i)
  rw [he] at h'
  split at h <;> split at h' <;> omega

private theorem pred_ne_succ {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finPred i ≠ finSucc i := by
  intro he
  have h := congrArg (@finSucc n) he
  rw [succ_pred] at h
  exact succ_succ_ne hn i h.symm

private theorem cycle_closed {n : ℕ} (p : Fin n → Prop)
    (hstep : ∀ i, p i → p (finSucc i)) (i : Fin n) (hi : p i) :
    ∀ j, p j := by
  have upward (a : Fin n) (ha : p a) (k : ℕ) (hak : a.val ≤ k) :
      ∀ hk : k < n, p ⟨k, hk⟩ := by
    induction k, hak using Nat.le_induction with
    | base =>
      intro _
      exact ha
    | succ k _ ih =>
      intro hk
      have hk' : k < n := by omega
      have hs := hstep ⟨k, hk'⟩ (ih hk')
      have he : finSucc (⟨k, hk'⟩ : Fin n) = ⟨k + 1, hk⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hk
      rw [he] at hs
      exact hs
  have hi_lt : i.val < n := i.isLt
  have hn : 0 < n := by omega
  have hlast : n - 1 < n := by omega
  have hl := upward i hi (n - 1) (by omega) hlast
  have hz : p ⟨0, hn⟩ := by
    have hs := hstep _ hl
    have he : finSucc (⟨n - 1, hlast⟩ : Fin n) = ⟨0, hn⟩ := by
      apply Fin.ext
      change (n - 1 + 1) % n = 0
      rw [Nat.sub_add_cancel hn, Nat.mod_self]
    rw [he] at hs
    exact hs
  intro j
  exact upward ⟨0, hn⟩ hz j.val (Nat.zero_le _) j.isLt

private theorem sum_succ {n : ℕ} (g : Fin n → ℕ) :
    (∑ i, g (finSucc i)) = ∑ i, g i := by
  let e : Equiv.Perm (Fin n) :=
    ⟨finSucc, finPred, pred_succ, succ_pred⟩
  exact Equiv.sum_comp e g

private theorem sum_pred {n : ℕ} (g : Fin n → ℕ) :
    (∑ i, g (finPred i)) = ∑ i, g i := by
  let e : Equiv.Perm (Fin n) :=
    ⟨finPred, finSucc, succ_pred, pred_succ⟩
  exact Equiv.sum_comp e g

private noncomputable def flag (p : Prop) : ℕ :=
  if p then 1 else 0

private theorem flag_true {p : Prop} (hp : p) : flag p = 1 := by
  simp [flag, hp]

private theorem flag_false {p : Prop} (hp : ¬ p) : flag p = 0 := by
  simp [flag, hp]

private theorem sum_flag_card {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    (∑ i, flag (p i)) = (Finset.univ.filter p).card := by
  classical
  calc
    _ = ∑ i, if p i then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : p i <;> simp [flag, h]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp

private theorem sum_flag_unique {α : Type*} [Fintype α]
    (p : α → Prop) (h : (∑ i, flag (p i)) = 1) :
    ∃ i, ∀ j, p j ↔ j = i := by
  classical
  rw [sum_flag_card] at h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  refine ⟨i, fun j => ?_⟩
  have he : j ∈ Finset.univ.filter p ↔ j ∈ ({i} : Finset α) := by rw [hi]
  simpa using he

private theorem sum_flag_zero {α : Type*} [Fintype α]
    (p : α → Prop) (h : (∑ i, flag (p i)) = 0) :
    ∀ i, ¬ p i := by
  classical
  rw [sum_flag_card, Finset.card_eq_zero] at h
  intro i hi
  have hm : i ∈ Finset.univ.filter p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  rw [h] at hm
  exact Finset.notMem_empty _ hm

private theorem sum_nat_le {α : Type*} [Fintype α]
    {f g : α → ℕ} (h : ∀ i, f i ≤ g i) :
    (∑ i, f i) ≤ ∑ i, g i :=
  Finset.sum_le_sum fun i _ => h i

private theorem sum_nat_eq {α : Type*} [Fintype α]
    {f g : α → ℕ} (h : ∀ i, f i = g i) :
    (∑ i, f i) = ∑ i, g i :=
  Finset.sum_congr rfl fun i _ => h i

private theorem cycle_count_arithmetic {n a b r u h s : ℕ}
    (hn : 4 ≤ n)
    (ht : a + b + r + u + h = n)
    (hbr : b = r)
    (hu : u ≤ b)
    (hs : a + h ≤ s)
    (hp : n ≤ s + a + a + u)
    (hz : h = 0 → u ≠ 1)
    (ho : h = 1 → u + 1 ≤ b) :
    (if Odd n then 3 else 2) ≤ s := by
  by_cases hnodd : Odd n
  · rw [if_pos hnodd]
    obtain ⟨k, hk⟩ := hnodd
    by_cases h0 : h = 0
    · have hne := hz h0
      omega
    · by_cases h1 : h = 1
      · have hle := ho h1
        omega
      · omega
  · rw [if_neg hnodd]
    by_cases h0 : h = 0
    · have hne := hz h0
      omega
    · by_cases h1 : h = 1
      · have hle := ho h1
        omega
      · omega

set_option maxHeartbeats 1600000 in
private theorem cyclic_selection_bound {n : ℕ} (hn : 4 ≤ n)
    {α : Type*} (side : Fin n → α) (D sel : Fin n → Prop)
    [DecidablePred sel]
    (hcross : ∀ i, side i ≠ side (finSucc i) → D i ∧ D (finSucc i))
    (hll : ∀ i, ¬ D i → ¬ D (finSucc i) → sel i)
    (hdl : ∀ i, D i → ¬ D (finSucc i) → D (finSucc (finSucc i)) → sel i)
    (hld : ∀ i, ¬ D i → D (finSucc i) → D (finPred i) → sel i)
    (hdd : ∀ i, D i → D (finSucc i) → ¬ sel i →
      side i ≠ side (finSucc i) ∧ ¬ D (finPred i) ∧ ¬ D (finSucc (finSucc i))) :
    (if Odd n then 3 else 2) ≤ (Finset.univ.filter sel).card := by
  classical
  let A := fun i => ¬ D i ∧ ¬ D (finSucc i)
  let B := fun i => D i ∧ ¬ D (finSucc i)
  let R := fun i => ¬ D i ∧ D (finSucc i)
  let U := fun i => D i ∧ D (finSucc i) ∧ ¬ sel i
  let H := fun i => D i ∧ D (finSucc i) ∧ sel i
  have hone : (∑ _i : Fin n, (1 : ℕ)) = n := by simp
  have ht0 (i : Fin n) :
      flag (A i) + flag (B i) + flag (R i) + flag (U i) + flag (H i) = 1 := by
    by_cases ha : D i <;> by_cases hb : D (finSucc i) <;>
      by_cases hs : sel i <;> simp [A, B, R, U, H, flag, ha, hb, hs]
  have ht := sum_nat_eq ht0
  simp only [Finset.sum_add_distrib, hone] at ht
  have hbr0 (i : Fin n) :
      flag (B i) + flag (D (finSucc i)) = flag (R i) + flag (D i) := by
    by_cases ha : D i <;> by_cases hb : D (finSucc i) <;>
      simp [B, R, flag, ha, hb]
  have hbr' := sum_nat_eq hbr0
  simp only [Finset.sum_add_distrib] at hbr'
  have hdshift : (∑ i, flag (D (finSucc i))) = ∑ i, flag (D i) :=
    sum_succ (fun i => flag (D i))
  rw [hdshift] at hbr'
  have hbr : (∑ i, flag (B i)) = ∑ i, flag (R i) := Nat.add_right_cancel hbr'
  have hUB (i : Fin n) (hi : U i) : B (finSucc i) :=
    ⟨hi.2.1, (hdd i hi.1 hi.2.1 hi.2.2).2.2⟩
  have hu0 (i : Fin n) : flag (U i) ≤ flag (B (finSucc i)) := by
    by_cases hi : U i
    · rw [flag_true hi, flag_true (hUB i hi)]
    · rw [flag_false hi]
      exact Nat.zero_le _
  have hu := sum_nat_le hu0
  have hbshift : (∑ i, flag (B (finSucc i))) = ∑ i, flag (B i) :=
    sum_succ (fun i => flag (B i))
  rw [hbshift] at hu
  have hs0 (i : Fin n) : flag (A i) + flag (H i) ≤ flag (sel i) := by
    by_cases ha : A i
    · have hh : ¬ H i := fun h => ha.1 h.1
      have hsel := hll i ha.1 ha.2
      simp [flag, ha, hh, hsel]
    · by_cases hh : H i
      · have hsel := hh.2.2
        simp [flag, ha, hh, hsel]
      · simp [flag, ha, hh]
  have hs := sum_nat_le hs0
  rw [Finset.sum_add_distrib] at hs
  have hp0 (i : Fin n) :
      1 ≤ flag (sel i) + flag (A (finSucc i)) + flag (A (finPred i)) + flag (U i) := by
    by_cases hsel : sel i
    · rw [flag_true hsel]
      omega
    · by_cases ha : D i
      · by_cases hb : D (finSucc i)
        · have hi : U i := ⟨ha, hb, hsel⟩
          rw [flag_true hi]
          omega
        · have hi : A (finSucc i) := ⟨hb, fun hz => hsel (hdl i ha hb hz)⟩
          rw [flag_true hi]
          omega
      · by_cases hb : D (finSucc i)
        · have hi : A (finPred i) := by
            refine ⟨fun hx => hsel (hld i ha hb hx), ?_⟩
            rw [succ_pred]
            exact ha
          rw [flag_true hi]
          omega
        · exact (hsel (hll i ha hb)).elim
  have hp := sum_nat_le hp0
  simp only [Finset.sum_add_distrib, hone] at hp
  have has : (∑ i, flag (A (finSucc i))) = ∑ i, flag (A i) :=
    sum_succ (fun i => flag (A i))
  have hap : (∑ i, flag (A (finPred i))) = ∑ i, flag (A i) :=
    sum_pred (fun i => flag (A i))
  rw [has, hap] at hp
  have hz : (∑ i, flag (H i)) = 0 → (∑ i, flag (U i)) ≠ 1 := by
    intro hzero huone
    have hnone := sum_flag_zero H hzero
    obtain ⟨i, hi⟩ := sum_flag_unique U huone
    have hui := (hi i).mpr rfl
    have hdiff := (hdd i hui.1 hui.2.1 hui.2.2).1
    have hconst : ∀ j, side j = side (finSucc i) := by
      apply cycle_closed (fun j => side j = side (finSucc i)) _ (finSucc i) rfl
      intro j hj
      have hji : j ≠ i := by
        intro he
        subst j
        exact hdiff hj
      have he : side j = side (finSucc j) := by
        by_contra hne
        obtain ⟨ha, hb⟩ := hcross j hne
        by_cases hsel : sel j
        · exact hnone j ⟨ha, hb, hsel⟩
        · exact hji ((hi j).mp ⟨ha, hb, hsel⟩)
      exact he.symm.trans hj
    exact hdiff (hconst i)
  have ho : (∑ i, flag (H i)) = 1 →
      (∑ i, flag (U i)) + 1 ≤ ∑ i, flag (B i) := by
    intro hsingle
    obtain ⟨j, hj⟩ := sum_flag_unique H hsingle
    have hhB (i : Fin n) (hi : H i) : B (finSucc i) := by
      refine ⟨hi.2.1, ?_⟩
      intro hz'
      by_cases hsel : sel (finSucc i)
      · have hnext : H (finSucc i) := ⟨hi.2.1, hz', hsel⟩
        exact succ_ne (by omega) i (((hj _).mp hnext).trans ((hj _).mp hi).symm)
      · have hprev := (hdd (finSucc i) hi.2.1 hz' hsel).2.1
        rw [pred_succ] at hprev
        exact hprev hi.1
    have hle0 (i : Fin n) :
        flag (U i) + flag (H i) ≤ flag (B (finSucc i)) := by
      by_cases hi : H i
      · have hnu : ¬ U i := fun h => h.2.2 hi.2.2
        rw [flag_false hnu, flag_true hi, flag_true (hhB i hi)]
      · rw [flag_false hi, Nat.add_zero]
        exact hu0 i
    have hle := sum_nat_le hle0
    rw [Finset.sum_add_distrib, hbshift, hsingle] at hle
    exact hle
  rw [← sum_flag_card sel]
  exact cycle_count_arithmetic hn ht hbr hu hs hp hz ho

end CyclicCounting

private theorem inactive_pair_side {K : Set (Fin d → ℝ)}
    {C J : Finset (Fin d → ℝ)} {q t : Fin d → ℝ}
    (P : SidePartitionData K C q J)
    (hq : q ∈ frontier K) (ht : t ∈ interior K)
    (hcard : (inactiveSet K {q} J t).card = 2) :
    ∃ rX : Fin P.k, ∀ w ∈ inactiveSet K {q} J t,
      ∃ hw : w ∈ J, (⟨w, hw⟩ : J) ∈ P.dist rX := by
  classical
  obtain ⟨y, z, hyz, he⟩ := Finset.card_eq_two.mp hcard
  have hy : y ∈ inactiveSet K {q} J t := by rw [he]; simp
  have hz : z ∈ inactiveSet K {q} J t := by rw [he]; simp
  have hyJ : y ∈ J := (Finset.mem_filter.mp hy).1
  have hzJ : z ∈ J := (Finset.mem_filter.mp hz).1
  have hyill : Illuminates K (t - q) y := by
    obtain ⟨q', hq', h⟩ := (Finset.mem_filter.mp hy).2
    have heq := Finset.mem_singleton.mp hq'
    subst q'
    exact h
  have hzill : Illuminates K (t - q) z := by
    obtain ⟨q', hq', h⟩ := (Finset.mem_filter.mp hz).2
    have heq := Finset.mem_singleton.mp hq'
    subst q'
    exact h
  have htq : t ≠ q := by
    intro heq
    subst t
    exact hq.2 ht
  have hqill : Illuminates K (t - q) q := by
    refine ⟨sub_ne_zero.mpr htq, 1, zero_lt_one, ?_⟩
    rw [one_smul, add_comm, sub_add_cancel]
    exact ht
  have hsup : IsSupportedPair K q y z :=
    ⟨hyz, t - q, hyill, hzill, hqill⟩
  obtain ⟨r, hyr, hzr⟩ :=
    P.valid.2.2.2.2.2.2.1 ⟨y, hyJ⟩ ⟨z, hzJ⟩ hsup
  refine ⟨r, ?_⟩
  intro w hw
  rw [he] at hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact ⟨hyJ, hyr⟩
  · exact ⟨hzJ, hzr⟩

private theorem cycle_range_of_common_vertex
    {α : Type*} {n m : ℕ} (f : Fin n → α) (g : Fin m → α)
    (R : α → α → Prop)
    (hfun : ∀ a b c, R a b → R a c → b = c)
    (hf : ∀ i, R (f i) (f (finSucc i)))
    (hg : ∀ i, R (g i) (g (finSucc i)))
    {i : Fin n} {j : Fin m} (he : f i = g j) :
    ∀ k, ∃ l, f l = g k := by
  apply cycle_closed (fun k => ∃ l, f l = g k) _ j ⟨i, he⟩
  intro k hk
  obtain ⟨l, hl⟩ := hk
  refine ⟨finSucc l, ?_⟩
  apply hfun (f l) _ _ (hf l)
  rw [hl]
  exact hg k

set_option maxHeartbeats 2400000 in
/-- **Lemma 5.3(1) (`\label{lem:runs}`):** Minimum selections: every considered odd cycle
retains at least `3` selected arrows, and every considered even cycle of order `≥ 4` retains
at least `2` selected arrows. -/
theorem lemma_runs_min_selections (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqC : q ∉ C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hJC : J ⊆ C)
    (P : SidePartitionData K C q J)
    (F : Finset (Fin d → ℝ)) (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    {t : Fin d → ℝ} (ht : t ∈ F)
    (hd12 : (inactiveSet K {q} J t).card = 1 ∨ (inactiveSet K {q} J t).card = 2)
    {len : ℕ} (f : Fin len → Fin d → ℝ)
    (hinj : Function.Injective f)
    (hcyc : ∀ r : Fin len, shiftArrow K {q} J F t (f r) (f (finSucc r)))
    (hcons : (Odd len ∧ 3 ≤ len ∧
        ((inactiveSet K {q} J t).card = 2 →
          ∀ rX : Fin P.k,
            (∀ w ∈ inactiveSet K {q} J t, ∃ hw : w ∈ J, (⟨w, hw⟩ : J) ∈ P.dist rX) →
            ∀ r : Fin len, ∀ hr : f r ∈ J, (⟨f r, hr⟩ : J) ∉ P.dist rX)) ∨
      (Even len ∧ 4 ≤ len)) :
    (if Odd len then 3 else 2) ≤
      (Finset.univ.filter (fun r : Fin len =>
        (t, f r, f (finSucc r)) ∈ sidesSelectedFinset P F)).card := by
  classical
  have hQ : (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K := by
    intro x hx
    have he : x = q := Finset.mem_singleton.mp hx
    exact he.symm ▸ hq
  have hJ : (J : Set (Fin d → ℝ)) ⊆ frontier K := fun _ hx => hC (hJC hx)
  have hdis : Disjoint ({q} : Finset (Fin d → ℝ)) J := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hxJ
    have he := Finset.mem_singleton.mp hx
    subst x
    exact hqC (hJC hxJ)
  have hTFJ := restricted_triangle_free hJC hTF
  have hdig := lemma_midpoint_digraph hd hK hQ hJ hdis hTFJ hF
  have hout := hdig.2.2.2.2.1 t ht
  have harrow := hdig.2.2.2.2.2 t ht
  have hmem (i : Fin len) : f i ∈ J := by
    have hi := (hcyc i).2.1
    simp only [activeSet, Finset.mem_sdiff] at hi
    exact hi.1
  let v := fun i : Fin len => (⟨f i, hmem i⟩ : J)
  have hedge (i : Fin len) :
      (unblockedGraph K {q} J).Adj (v i) (v (finSucc i)) :=
    harrow _ _ (hcyc i)
  have h3 : 3 ≤ len := by
    rcases hcons with h | h
    · exact h.2.1
    · omega
  have h4 : 4 ≤ len := by
    by_contra h
    have he : len = 3 := by omega
    subst len
    have h01 : (compatGraph K J).Adj (v ⟨0, by decide⟩) (v ⟨1, by decide⟩) :=
      (hedge ⟨0, by decide⟩).1
    have h12 : (compatGraph K J).Adj (v ⟨1, by decide⟩) (v ⟨2, by decide⟩) :=
      (hedge ⟨1, by decide⟩).1
    have h20 : (compatGraph K J).Adj (v ⟨2, by decide⟩) (v ⟨0, by decide⟩) := by
      have hw : finSucc (⟨2, by decide⟩ : Fin 3) = ⟨0, by decide⟩ := by
        apply Fin.ext
        change (2 + 1) % 3 = 0
        decide
      have ha := hedge (⟨2, by decide⟩ : Fin 3)
      rw [hw] at ha
      exact ha.1
    exact hTFJ _ _ _ h01 h12 h20.symm
  let side := fun i : Fin len => sideOf P (v i)
  let D := fun i : Fin len => isDist P (v i)
  let sel := fun i : Fin len => (t, f i, f (finSucc i)) ∈ sidesSelectedFinset P F
  have hside (i : Fin len) : v i ∈ P.part (side i) :=
    Classical.choose_spec (exists_mem_part P (v i))
  have hcross (i : Fin len) (hne : side i ≠ side (finSucc i)) :
      D i ∧ D (finSucc i) :=
    P.valid.2.2.2.2.2.1 (side i) (side (finSucc i)) hne
      (v i) (hside i) (v (finSucc i)) (hside (finSucc i)) (hedge i)
  have hprev (i : Fin len) :
      shiftArrow K {q} J F t (f (finPred i)) (f i) := by
    have h := hcyc (finPred i)
    rwa [succ_pred] at h
  have hpn (i : Fin len) : f (finPred i) ≠ f (finSucc i) :=
    fun he => pred_ne_succ h3 i (hinj he)
  have hsn (i : Fin len) : f (finSucc (finSucc i)) ≠ f i :=
    fun he => succ_succ_ne h3 i (hinj he)
  have hon (i : Fin len) :
      onDirectedCycle K q J F t (f i) (f (finSucc i)) len :=
    ⟨f, hinj, hcyc, i, rfl, rfl⟩
  have hselectable (i : Fin len) :
      isSelectableArrow K {q} J F t (f i) (f (finSucc i)) :=
    ⟨ht, hcyc i, ⟨f (finPred i), hpn i, hprev i⟩,
      ⟨f (finSucc (finSucc i)), hsn i, hcyc (finSucc i)⟩⟩
  have hselect (i : Fin len)
      (hrule :
        (side i = side (finSucc i) ∧
          ((¬ D i ∧ ¬ D (finSucc i)) ∨ (D i ∧ D (finSucc i)))) ∨
        (side i = side (finSucc i) ∧ D i ∧ ¬ D (finSucc i) ∧
          D (finSucc (finSucc i))) ∨
        (side i = side (finSucc i) ∧ ¬ D i ∧ D (finSucc i) ∧ D (finPred i)) ∨
        (side i ≠ side (finSucc i) ∧ (D (finPred i) ∨ D (finSucc (finSucc i))))) :
      sel i := by
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨ht, Finset.mem_product.mpr ⟨hmem i, hmem (finSucc i)⟩⟩
    · refine ⟨ht, hselectable i, hmem i, hmem (finSucc i), ?_, ?_⟩
      · rcases hd12 with hd1 | hd2
        · exact Or.inl ⟨hd1, len, h4, hon i⟩
        · obtain ⟨rX, hrX⟩ := inactive_pair_side P hq (hF ht) hd2
          refine Or.inr ⟨hd2, rX, hrX, ?_⟩
          rcases hcons with ⟨hodd, hlen, hav⟩ | ⟨heven, hlen⟩
          · refine Or.inl ⟨len, hodd, hlen, hon i, ?_⟩
            intro w hw hwJ
            obtain ⟨g, _, hg, ⟨j, hj, _⟩, ⟨k, hk⟩⟩ := hw
            obtain ⟨l, hl⟩ := cycle_range_of_common_vertex f g
              (shiftArrow K {q} J F t) hout hcyc hg
              (i := i) (j := j) hj.symm k
            have he : f l = w := hl.trans hk
            clear hk
            subst w
            exact hav hd2 rX hrX l hwJ
          · exact Or.inr (Or.inl ⟨len, heven, hlen, hon i⟩)
      · rcases hrule with h | ⟨hs, ha, hb, hz⟩ | ⟨hs, ha, hb, hx⟩ | ⟨hs, hf⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨hs, ha, hb, f (finSucc (finSucc i)),
            hsn i, hcyc (finSucc i), hmem _, hz⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hs, ha, hb, f (finPred i),
            hpn i, hprev i, hmem _, hx⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hs, f (finPred i), f (finSucc (finSucc i)), hpn i, hsn i,
              hprev i, hcyc (finSucc i), hmem _, hmem _, hf⟩)))
  have hll (i : Fin len) (ha : ¬ D i) (hb : ¬ D (finSucc i)) : sel i := by
    have hs : side i = side (finSucc i) := by
      by_contra hne
      exact ha (hcross i hne).1
    exact hselect i (Or.inl ⟨hs, Or.inl ⟨ha, hb⟩⟩)
  have hdl (i : Fin len) (ha : D i) (hb : ¬ D (finSucc i))
      (hz : D (finSucc (finSucc i))) : sel i := by
    have hs : side i = side (finSucc i) := by
      by_contra hne
      exact hb (hcross i hne).2
    exact hselect i (Or.inr (Or.inl ⟨hs, ha, hb, hz⟩))
  have hld (i : Fin len) (ha : ¬ D i) (hb : D (finSucc i))
      (hx : D (finPred i)) : sel i := by
    have hs : side i = side (finSucc i) := by
      by_contra hne
      exact ha (hcross i hne).1
    exact hselect i (Or.inr (Or.inr (Or.inl ⟨hs, ha, hb, hx⟩)))
  have hdd (i : Fin len) (ha : D i) (hb : D (finSucc i)) (hn : ¬ sel i) :
      side i ≠ side (finSucc i) ∧ ¬ D (finPred i) ∧ ¬ D (finSucc (finSucc i)) := by
    have hs : side i ≠ side (finSucc i) := by
      intro he
      exact hn (hselect i (Or.inl ⟨he, Or.inr ⟨ha, hb⟩⟩))
    refine ⟨hs, ?_, ?_⟩
    · intro hx
      exact hn (hselect i (Or.inr (Or.inr (Or.inr ⟨hs, Or.inl hx⟩))))
    · intro hz
      exact hn (hselect i (Or.inr (Or.inr (Or.inr ⟨hs, Or.inr hz⟩))))
  exact cyclic_selection_bound h4 side D sel hcross hll hdl hld hdd

end HadwigerCommonVertex.SidesRuns
