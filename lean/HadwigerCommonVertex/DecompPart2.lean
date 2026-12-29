-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerCommonVertex.DecompPart1
public import HadwigerCommonVertex.VertexCover
public import HadwigerNoTriple.Isolated
public import HadwigerNoTriple.UniformGap

/-!
# Sections 4.3 & 4.4: Combining Component Tests (Vertex Cover) and Polytopes

Proves:
1. `theorem_1_4_part2_vcover`: combines `Theorem 1.5` (`VertexCover`) across the connected
   components of `H[R]` via `Lemma 2.2`, `Lemma 2.1`, and `Lemma 4.1` (dominated-leaf reduction).
2. `theorem_1_1_part2_proof` & `theorem_1_1_proof` (`\label{thm:polytopes}`, Section 4.4):
   proves both parts of Theorem 1.1 on `d`-dimensional polytopes, using
   `FiniteReduction.theorem_1_1_part1`, `theorem_1_4_part1_proof`, `theorem_1_4_part2_vcover`,
   `theorem_1_5_proof`, and Danzer–Grünbaum's antipodal parallelotope characterization from
   `HadwigerNoTriple.Isolated`.
-/

open MeasureTheory Set Finset
open scoped Pointwise ENNReal Classical

@[expose] public section

namespace HadwigerCommonVertex.DecompPart2

open HadwigerCommonVertex.FiniteReduction
open HadwigerCommonVertex.MidpointRoles
open HadwigerCommonVertex.Patches
open HadwigerCommonVertex.GallaiEdmonds
open HadwigerCommonVertex.Integrated
open HadwigerCommonVertex.SparseBarrier
open HadwigerCommonVertex.VertexCover
open HadwigerCommonVertex.DecompPart1

variable {d : ℕ}

private lemma mem_activeOutputs {K : Set (Fin d → ℝ)} {C J F : Finset (Fin d → ℝ)}
    {q x : Fin d → ℝ} :
    x ∈ activeOutputs K C q J F ↔
      ∃ t ∈ F, ∃ i ∈ J, i ∈ activeSet K {q} C t ∧ t + i = x := by
  simp only [activeOutputs, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨t, i, ⟨⟨ht, hi⟩, ha⟩, rfl⟩; exact ⟨t, ht, i, hi, ha, rfl⟩
  · rintro ⟨t, ht, i, hi, ha, rfl⟩; exact ⟨t, i, ⟨⟨ht, hi⟩, ha⟩, rfl⟩

private lemma mem_exclusiveInactiveOutputs {K : Set (Fin d → ℝ)} {C J F : Finset (Fin d → ℝ)}
    {q x : Fin d → ℝ} {Ω : Set (Fin d → ℝ)} :
    x ∈ exclusiveInactiveOutputs K C q J F Ω ↔
      ∃ t ∈ F, ∃ i ∈ J, t ∈ Ω ∧ i ∉ activeSet K {q} C t ∧
        t + i ∉ interior K + (((insert q C).erase i : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ∧
        t + i = x := by
  simp only [exclusiveInactiveOutputs, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Prod.exists]
  constructor
  · rintro ⟨t, i, ⟨⟨ht, hi⟩, h1, h2, h3⟩, rfl⟩
    refine ⟨t, ht, i, hi, h1, h2, ?_, rfl⟩
    convert h3 using 2
    ext y; simp [Finset.mem_erase, Finset.mem_insert]
  · rintro ⟨t, ht, i, hi, h1, h2, h3, rfl⟩
    refine ⟨t, i, ⟨⟨ht, hi⟩, h1, h2, ?_⟩, rfl⟩
    convert h3 using 2
    ext y; simp [Finset.mem_erase, Finset.mem_insert]

/-- Helper: `translateEnvelope μ {q} = 1` for any Borel probability measure `μ`. -/
private lemma translateEnvelope_singleton (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (q : Fin d → ℝ) :
    translateEnvelope μ ({q} : Set (Fin d → ℝ)) = 1 := by
  unfold translateEnvelope
  have hmap_univ : translateMeasure μ q Set.univ = 1 := by
    unfold translateMeasure
    have hmeas : Measurable (fun t : Fin d → ℝ => t + q) := measurable_id.add_const q
    rw [Measure.map_apply hmeas MeasurableSet.univ]
    simp
  have hinf : sInf {r : ℝ≥0∞ | ∃ ν : Measure (Fin d → ℝ),
      (∀ x ∈ ({q} : Set (Fin d → ℝ)), translateMeasure μ x ≤ ν) ∧ ν Set.univ = r} = 1 := by
    apply le_antisymm
    · refine sInf_le ⟨translateMeasure μ q, fun x hx => ?_, hmap_univ⟩
      rw [Set.mem_singleton_iff.mp hx]
    · refine le_sInf ?_
      rintro r ⟨ν, hν, rfl⟩
      have h1 := hν q (Set.mem_singleton q) Set.univ
      rwa [hmap_univ] at h1
  rw [hinf]; simp

/-- Helper: any matching in a finite graph covers `2 * M.card` vertices. -/
private lemma card_sat_eq_two_mul {V : Type*} [Fintype V]
    (F : SimpleGraph V) {M : Finset (Sym2 V)} (hM : IsGraphMatching F M) :
    (Finset.univ.filter (fun v : V => matchingSaturates M v)).card = 2 * M.card := by
  have hbi : Finset.univ.filter (fun v : V => matchingSaturates M v) =
      M.biUnion (fun e => Finset.univ.filter (fun v : V => v ∈ e)) := by
    ext v
    constructor
    · intro hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨e, he, hve⟩
      exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hve⟩⟩
    · intro hv
      rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, e, he, (Finset.mem_filter.mp hve).2⟩
  rw [hbi]
  rw [Finset.card_biUnion (fun e₁ he₁ e₂ he₂ hne => by
    change Disjoint _ _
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

/-- Helper: if `F` has a perfect matching, then `geExposable F = ∅`, `geNeighbors F = ∅`,
and `geRemainder F = Set.univ`. -/
private lemma ge_of_hasPerfectMatching {V : Type*} [Fintype V]
    (F : SimpleGraph V) (hPM : HasPerfectMatching F) :
    geExposable F = ∅ ∧ geNeighbors F = ∅ ∧ geRemainder F = Set.univ := by
  rcases hPM with ⟨M0, hM0⟩
  have h2M0 : 2 * M0.card = Fintype.card V := by
    have h := card_sat_eq_two_mul F hM0.1
    have hall : Finset.univ.filter (fun v : V => matchingSaturates M0 v) = Finset.univ := by
      ext v; simp [hM0.2 v]
    rw [hall, Finset.card_univ] at h
    exact h.symm
  have hE : geExposable F = ∅ := by
    ext v; simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨M, hMmax, hv_unsat⟩
    have hle : M0.card ≤ M.card := hMmax.2 M0 hM0.1
    have hsat := card_sat_eq_two_mul F hMmax.1
    have hsub : Finset.univ.filter (fun w : V => matchingSaturates M w) ⊆ Finset.univ.erase v := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨fun h => hv_unsat (h ▸ (Finset.mem_filter.mp hw).2), Finset.mem_univ _⟩
    have hcard_le := Finset.card_le_card hsub
    rw [hsat, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard_le
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  have hA : geNeighbors F = ∅ := by
    ext a; simp [geNeighbors, hE]
  have hR : geRemainder F = Set.univ := by
    ext r; simp [geRemainder, hE, hA]
  exact ⟨hE, hA, hR⟩

/-- Helper: extreme points of a convex set are in convex position. -/
private lemma extremePoints_inConvexPosition {K : Set (Fin d → ℝ)} (hK : Convex ℝ K)
    (Z : Finset (Fin d → ℝ)) (hZ : (Z : Set (Fin d → ℝ)) ⊆ K.extremePoints ℝ) :
    InConvexPosition Z := by
  intro z hz hmem
  have hz_ext : z ∈ K.extremePoints ℝ := hZ (Finset.mem_coe.mpr hz)
  have hmem' : z ∈ convexHull ℝ ((Z.erase z : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    convert hmem using 2
    ext x
    simp [Finset.mem_erase]
  -- Express `z` as a convex combination in `Z.erase z`!
  rw [Finset.convexHull_eq] at hmem'
  rcases hmem' with ⟨w, hw_nn, hw_sum, hcm⟩
  -- Pick `a ∈ Z.erase z` with `w a > 0`:
  have hex_pos : ∃ a ∈ Z.erase z, 0 < w a := by
    by_contra hall
    push Not at hall
    have hzero : ∑ x ∈ Z.erase z, w x = 0 :=
      Finset.sum_eq_zero fun x hx => le_antisymm (hall x hx) (hw_nn x hx)
    linarith
  rcases hex_pos with ⟨a, ha_er, hwa_pos⟩
  have haz : a ≠ z := (Finset.mem_erase.mp ha_er).1
  have haK : a ∈ K := (hZ (Finset.mem_coe.mpr (Finset.mem_of_mem_erase ha_er))).1
  by_cases hwa1 : w a = 1
  · -- Then all other weights are `0`, so `z = a`, contradicting `a ≠ z`!
    have hother : ∀ x ∈ Z.erase z, x ≠ a → w x = 0 := by
      intro x hx hxa
      have hsum_er : ∑ y ∈ (Z.erase z).erase a, w y = 0 := by
        have := Finset.add_sum_erase (Z.erase z) w ha_er
        linarith
      have hnn_er : ∀ y ∈ (Z.erase z).erase a, 0 ≤ w y := fun y hy => hw_nn y (Finset.mem_of_mem_erase hy)
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn_er).mp hsum_er x (Finset.mem_erase.mpr ⟨hxa, hx⟩)
    have hcm_eq : (Z.erase z).centerMass w id = a := by
      simp only [Finset.centerMass, hw_sum, inv_one, one_smul, id_eq]
      rw [Finset.sum_eq_single a]
      · simp [hwa1]
      · intro x hx hxa; simp [hother x hx hxa]
      · intro h; exact (h ha_er).elim
    exact haz (hcm_eq.symm.trans hcm)
  · -- `0 < w a < 1`, so `z ∈ openSegment ℝ a y` where `y` is the centerMass on `(Z.erase z).erase a`!
    have hwa_lt1 : w a < 1 := by
      have hle : w a ≤ ∑ x ∈ Z.erase z, w x := Finset.single_le_sum hw_nn ha_er
      exact lt_of_le_of_ne (hle.trans_eq hw_sum) hwa1
    let rem := (Z.erase z).erase a
    have hrem_sum : ∑ x ∈ rem, w x = 1 - w a := by
      have := Finset.add_sum_erase (Z.erase z) w ha_er
      linarith
    have hrem_pos : 0 < ∑ x ∈ rem, w x := by linarith
    let y := rem.centerMass w id
    have hyK : y ∈ K := by
      refine hK.centerMass_mem (fun x hx => hw_nn x (Finset.mem_of_mem_erase hx)) hrem_pos ?_
      intro x hx
      exact (hZ (Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))).1
    have hseg : z ∈ openSegment ℝ a y := by
      refine ⟨w a, 1 - w a, hwa_pos, by linarith, by ring, ?_⟩
      have hy_eq : (1 - w a) • y = ∑ x ∈ rem, w x • x := by
        dsimp [y, Finset.centerMass]
        rw [hrem_sum, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
      rw [hy_eq, ← hcm]
      simp only [Finset.centerMass, hw_sum, inv_one, one_smul, id_eq]
      exact Finset.add_sum_erase (Z.erase z) (fun x => w x • x) ha_er
    exact haz (hz_ext.2 haK hyK hseg)

private theorem theorem_1_4_part2_gen (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqC : q ∉ C)
    (hTF : IsTriangleFree (compatGraph K C))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1)
    (hNoE : ¬ ∃ v ∈ geExposableFinset K C, AreCompatible K q v)
    (hmNe : minLights K ((insert q C : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ≠
      minLights K (C : Set (Fin d → ℝ)))
    (hPM : HasPerfectMatching (unblockedGraph K {q} (geRemainderFinset K C)))
    (W S : Finset (Fin d → ℝ) → Prop)
    (hSW : ∀ J ∈ compVertexSets (unblockedGraph K {q} (geRemainderFinset K C)), S J → W J)
    (hW_bound : ∀ J ∈ compVertexSets (unblockedGraph K {q} (geRemainderFinset K C)),
      IsCase2Component K (geRemainderFinset K C) q J → W J →
      WeakComponentBound K (geRemainderFinset K C) q J)
    (hS_bound : ∀ J ∈ compVertexSets (unblockedGraph K {q} (geRemainderFinset K C)),
      IsCase2Component K (geRemainderFinset K C) q J → S J →
      StrictComponentBound K (geRemainderFinset K C) q J)
    (hW_leaf : ∀ J ∈ compVertexSets (unblockedGraph K {q} (geRemainderFinset K C)),
      IsCase2Component K (geRemainderFinset K C) q J → W J →
      Even J.card → HasPerfectMatching (unblockedGraph K {q} J) →
      ∀ a ∈ J, ∀ i ∈ J, a ≠ i →
      (∀ v : Fin d → ℝ, Illuminates K v a → Illuminates K v i) →
      ((J.erase a).erase i).Nonempty →
      WeakComponentBound K (((geRemainderFinset K C).erase a).erase i) q ((J.erase a).erase i)) :
    let Z : Finset (Fin d → ℝ) := insert q C
    let R := geRemainderFinset K C
    let HR := unblockedGraph K {q} R
    Even R.card ∧
    (∀ J ∈ compVertexSets HR,
      J.Nonempty ∧ Even J.card ∧ HasPerfectMatching (unblockedGraph K {q} J) ∧
      ∀ u : J, ∃ v : J, (unblockedGraph K {q} J).Adj u v) ∧
    ((∀ J ∈ compVertexSets HR, W J) →
      (minLights K (Z : Set (Fin d → ℝ)) : ℝ) ≤ translateEnvelope μ (Z : Set (Fin d → ℝ))) ∧
    ((∀ J ∈ compVertexSets HR, S J) →
      StrictnessHypotheses K Z μ →
      (minLights K (Z : Set (Fin d → ℝ)) : ℝ) < translateEnvelope μ (Z : Set (Fin d → ℝ))) := by
  intro Z R HR
  have hNoE' : ∀ v ∈ geExposableFinset K C, ¬ AreCompatible K q v := by
    intro v hv hcompat; exact hNoE ⟨v, hv, hcompat⟩
  obtain ⟨hReven, hPM_GR, hmR, hlift_weak, hlift_strict⟩ :=
    decomp_step2_reduce_to_R hd hK hC hq hqC hTF hNoE' hmNe μ hμ
  have hRC : R ⊆ C := by
    intro x hx
    simp only [R, geRemainderFinset, Finset.mem_filter] at hx
    exact hx.1
  have hR_front : (R : Set (Fin d → ℝ)) ⊆ frontier K := (Finset.coe_subset.mpr hRC).trans hC
  have hqR : q ∉ R := fun h => hqC (hRC h)
  have hTF_R : IsTriangleFree (compatGraph K R) := fun a b c hab hbc hac =>
    hTF ⟨a.1, hRC a.2⟩ ⟨b.1, hRC b.2⟩ ⟨c.1, hRC c.2⟩ hab hbc hac
  have hQ_front : (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K := by simpa using hq
  have hDisj_qR : Disjoint ({q} : Finset (Fin d → ℝ)) R := by simpa using hqR
  -- Part A: Every connected component `J` of `HR` is nonempty, even, has a perfect matching in `H[J]`,
  -- and has no isolated vertices!
  rcases hPM with ⟨MR, hMR⟩
  have hcomp_props : ∀ J ∈ compVertexSets HR,
      J.Nonempty ∧ Even J.card ∧ HasPerfectMatching (unblockedGraph K {q} J) ∧
      ∀ u : J, ∃ v : J, (unblockedGraph K {q} J).Adj u v := by
    intro J ⟨c, hc⟩
    have hJR : J ⊆ R := fun x hx => ((hc x).mp hx).1
    have hJne : J.Nonempty := by
      obtain ⟨u, hu⟩ := c.nonempty_supp
      exact ⟨u.1, (hc u.1).mpr ⟨u.2, hu⟩⟩
    have hPM_J : HasPerfectMatching (unblockedGraph K {q} J) := by
      let emb : J → R := fun x => ⟨x.1, hJR x.2⟩
      have hemb_inj : Function.Injective emb := fun a b h =>
        Subtype.ext (congrArg (Subtype.val : R → Fin d → ℝ) h)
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
          have hcomp_eq : HR.connectedComponentMk a = HR.connectedComponentMk b :=
            SimpleGraph.ConnectedComponent.sound (hMR.1.1 _ heMR).reachable
          have hu_c : HR.connectedComponentMk (emb u) = c := ((hc u.1).mp u.2).2
          have haJ : a.1 ∈ J := (hc a.1).mpr ⟨a.2, by
            rcases Sym2.mem_iff.mp hu_in with h | h
            · rw [← h]; exact hu_c
            · exact hcomp_eq.trans (h ▸ hu_c)⟩
          have hbJ : b.1 ∈ J := (hc b.1).mpr ⟨b.2, by
            rcases Sym2.mem_iff.mp hu_in with h | h
            · exact hcomp_eq.symm.trans (h ▸ hu_c)
            · rw [← h]; exact hu_c⟩
          refine ⟨s(⟨a.1, haJ⟩, ⟨b.1, hbJ⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, heMR⟩, ?_⟩
          rcases Sym2.mem_iff.mp hu_in with h | h
          · exact Sym2.mem_iff.mpr (Or.inl (Subtype.ext (congrArg (Subtype.val : R → Fin d → ℝ) h)))
          · exact Sym2.mem_iff.mpr (Or.inr (Subtype.ext (congrArg (Subtype.val : R → Fin d → ℝ) h)))
    rcases hPM_J with ⟨MJ, hMJ⟩
    have hJeven : Even J.card := by
      have h2 := card_sat_eq_two_mul (unblockedGraph K {q} J) hMJ.1
      have hall : Finset.univ.filter (fun v : J => matchingSaturates MJ v) = Finset.univ := by
        ext v; simp [hMJ.2 v]
      rw [hall, Finset.card_univ, Fintype.card_coe] at h2
      exact ⟨MJ.card, by omega⟩
    have hno_iso : ∀ u : J, ∃ v : J, (unblockedGraph K {q} J).Adj u v := by
      intro u
      rcases hMJ.2 u with ⟨e, heMJ, hue⟩
      have hedge := hMJ.1.1 e heMJ
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hue with rfl | rfl
        · exact ⟨b, hedge⟩
        · exact ⟨a, hedge.symm⟩
    exact ⟨hJne, hJeven, ⟨MJ, hMJ⟩, hno_iso⟩
  -- Part B: `IsCase2Component K R q J` holds for every `J ∈ compVertexSets HR`!
  have hgeR : geExposableFinset K R = ∅ ∧ geRemainderFinset K R = R := by
    have ⟨hE, _, hRset⟩ := ge_of_hasPerfectMatching (compatGraph K R) hPM_GR
    refine ⟨?_, ?_⟩
    · ext x; simp [geExposableFinset, hE]
    · ext x; simp [geRemainderFinset, hRset]
  have hmR_ne : minLights K ((insert q R : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ≠
      minLights K (R : Set (Fin d → ℝ)) := by
    rw [hmR, minLights_eq_card_sub_maxMatchingSize hd hK hR_front hTF_R]
    rcases hPM_GR with ⟨MGR, hMGR⟩
    have h2MGR : 2 * MGR.card = R.card := by
      have h := card_sat_eq_two_mul (compatGraph K R) hMGR.1
      have hall : Finset.univ.filter (fun v : R => matchingSaturates MGR v) = Finset.univ := by
        ext v; simp [hMGR.2 v]
      rw [hall, Finset.card_univ, Fintype.card_coe] at h
      exact h.symm
    obtain ⟨Mmax, hMmax, hcard⟩ := exists_isMaximumMatching (compatGraph K R)
    have h1 : MGR.card ≤ Mmax.card := hMmax.2 MGR hMGR.1
    have h2 : 2 * Mmax.card ≤ R.card := by
      have h := card_sat_eq_two_mul (compatGraph K R) hMmax.1
      have hle := Finset.card_le_univ (Finset.univ.filter (fun v : R => matchingSaturates Mmax v))
      rw [h, Fintype.card_coe] at hle; exact hle
    rw [← hcard]
    dsimp only [R] at h2MGR h2 ⊢
    omega
  have hCase2_R : ∀ J ∈ compVertexSets HR, IsCase2Component K R q J := by
    intro J hJ
    refine ⟨hR_front, hq, hqR, hTF_R, ?_, ?_, ?_, ?_⟩
    · rw [hgeR.1]; simp
    · convert hmR_ne using 2
      ext x; simp [Finset.mem_insert]
    · rw [hgeR.2]; exact ⟨MR, hMR⟩
    · rw [hgeR.2]; exact hJ
  -- Enumerate the connected component vertex sets of `HR` as a Finset `Comps`:
  let compOf : HR.ConnectedComponent → Finset (Fin d → ℝ) := fun c =>
    R.filter (fun x => ∃ hx : x ∈ R, (⟨x, hx⟩ : R) ∈ c.supp)
  have hcompOf_mem : ∀ c : HR.ConnectedComponent, compOf c ∈ compVertexSets HR := by
    intro c; refine ⟨c, fun x => ?_⟩
    simp only [compOf, Finset.mem_filter]
    exact ⟨fun h => h.2, fun ⟨hx, hsupp⟩ => ⟨hx, hx, hsupp⟩⟩
  have hcompOf_inj : Function.Injective compOf := by
    intro c₁ c₂ hEq
    obtain ⟨u, hu⟩ := c₁.nonempty_supp
    have hu1 : u.1 ∈ compOf c₁ := Finset.mem_filter.mpr ⟨u.2, u.2, hu⟩
    rw [hEq] at hu1
    rcases (Finset.mem_filter.mp hu1).2 with ⟨_, hu2⟩
    exact hu.symm.trans hu2
  let Comps : Finset (Finset (Fin d → ℝ)) := Finset.univ.image compOf
  have hComps_disj : ∀ J₁ ∈ Comps, ∀ J₂ ∈ Comps, J₁ ≠ J₂ → Disjoint J₁ J₂ := by
    intro J₁ h1 J₂ h2 hne
    rcases Finset.mem_image.mp h1 with ⟨c₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨c₂, _, rfl⟩
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases (Finset.mem_filter.mp hx1).2 with ⟨hxR, hsupp1⟩
    rcases (Finset.mem_filter.mp hx2).2 with ⟨_, hsupp2⟩
    exact hne (congrArg compOf (hsupp1.symm.trans hsupp2))
  have hComps_biUnion : Comps.biUnion id = R := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Comps, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, hx⟩; exact (Finset.mem_filter.mp hx).1
    · intro hxR
      exact ⟨compOf (HR.connectedComponentMk ⟨x, hxR⟩), ⟨_, rfl⟩,
        Finset.mem_filter.mpr ⟨hxR, hxR, rfl⟩⟩
  have hComps_sum_card : ∑ J ∈ Comps, J.card = R.card := by
    have h := Finset.card_biUnion (s := Comps) (t := id)
      (fun J₁ h1 J₂ h2 hne => hComps_disj J₁ h1 J₂ h2 hne)
    rw [hComps_biUnion] at h
    exact h.symm
  -- Key disjointness lemma across subsets of distinct `HR`-components:
  have hact_disj : ∀ {A₁ A₂ : Finset (Fin d → ℝ)} {c₁ c₂ : HR.ConnectedComponent},
      c₁ ≠ c₂ → A₁ ⊆ compOf c₁ → A₂ ⊆ compOf c₂ →
      ∀ (F : Finset (Fin d → ℝ)), (F : Set (Fin d → ℝ)) ⊆ interior K →
        Disjoint (activeOutputs K R q A₁ F) (activeOutputs K R q A₂ F) := by
    intro A₁ A₂ c₁ c₂ hne hA₁ hA₂ F hF
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_activeOutputs.mp hx1 with ⟨t₁, ht1, i₁, hi1A, hi1act, rfl⟩
    rcases mem_activeOutputs.mp hx2 with ⟨t₂, ht2, i₂, hi2A, hi2act, hEq⟩
    have hi1c := Finset.mem_filter.mp (hA₁ hi1A)
    have hi2c := Finset.mem_filter.mp (hA₂ hi2A)
    have hi_ne : i₁ ≠ i₂ := by
      intro h; subst h
      exact hne (hi1c.2.choose_spec.symm.trans hi2c.2.choose_spec)
    have hunblk := lemma_midpoint_unblocked hd hK hQ_front hR_front (hF ht1) (hF ht2)
      hi1c.1 hi2c.1 hi_ne hi2act hEq.symm
    have hadj : HR.Adj ⟨i₁, hi1c.1⟩ ⟨i₂, hi2c.1⟩ := hunblk
    have hmk : HR.connectedComponentMk ⟨i₁, hi1c.1⟩ = HR.connectedComponentMk ⟨i₂, hi2c.1⟩ :=
      SimpleGraph.ConnectedComponent.sound hadj.reachable
    exact hne (hi1c.2.choose_spec.symm.trans (hmk.trans hi2c.2.choose_spec))
  have hexcl_disj_act : ∀ {c₁ c₂ : HR.ConnectedComponent} (Ω : Set (Fin d → ℝ)),
      c₁ ≠ c₂ → ∀ (F : Finset (Fin d → ℝ)), (F : Set (Fin d → ℝ)) ⊆ interior K →
        Disjoint (exclusiveInactiveOutputs K R q (compOf c₁) F Ω) (activeOutputs K R q (compOf c₂) F) := by
    intro c₁ c₂ Ω hne F hF
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_exclusiveInactiveOutputs.mp hx1 with ⟨t₁, ht1, i₁, hi1A, _, _, _, rfl⟩
    rcases mem_activeOutputs.mp hx2 with ⟨t₂, ht2, i₂, hi2A, hi2act, hEq⟩
    have hi1c := Finset.mem_filter.mp hi1A
    have hi2c := Finset.mem_filter.mp hi2A
    have hi_ne : i₁ ≠ i₂ := by
      intro h; subst h
      exact hne (hi1c.2.choose_spec.symm.trans hi2c.2.choose_spec)
    have hunblk := lemma_midpoint_unblocked hd hK hQ_front hR_front (hF ht1) (hF ht2)
      hi1c.1 hi2c.1 hi_ne hi2act hEq.symm
    have hadj : HR.Adj ⟨i₁, hi1c.1⟩ ⟨i₂, hi2c.1⟩ := hunblk
    have hmk : HR.connectedComponentMk ⟨i₁, hi1c.1⟩ = HR.connectedComponentMk ⟨i₂, hi2c.1⟩ :=
      SimpleGraph.ConnectedComponent.sound hadj.reachable
    exact hne (hi1c.2.choose_spec.symm.trans (hmk.trans hi2c.2.choose_spec))
  have hact_subset_FR : ∀ {A : Finset (Fin d → ℝ)} (hAR : A ⊆ R)
      (F : Finset (Fin d → ℝ)) (hF : (F : Set (Fin d → ℝ)) ⊆ interior K),
      activeOutputs K R q A F ⊆
        (F + R).filter (fun x => x ∉ interior K + (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) := by
    intro A hAR F hF x hx
    rcases mem_activeOutputs.mp hx with ⟨t, htF, i, hiA, hiact, rfl⟩
    have hdig := lemma_midpoint_digraph hd hK hQ_front hR_front hDisj_qR hTF_R hF
    refine Finset.mem_filter.mpr ⟨Finset.add_mem_add htF (hAR hiA), hdig.1 t htF i hiact⟩
  have hexcl_subset_FR : ∀ {A : Finset (Fin d → ℝ)} (hAR : A ⊆ R) (Ω : Set (Fin d → ℝ))
      (F : Finset (Fin d → ℝ)),
      exclusiveInactiveOutputs K R q A F Ω ⊆
        (F + R).filter (fun x => x ∉ interior K + (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) := by
    intro A hAR Ω F x hx
    rcases mem_exclusiveInactiveOutputs.mp hx with ⟨t, htF, i, hiA, _, _, hnot, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.add_mem_add htF (hAR hiA), fun hmem => hnot ?_⟩
    rcases Set.mem_add.mp hmem with ⟨u, hu, y, hy, hEq⟩
    have hyq : y = q := Finset.mem_singleton.mp (Finset.mem_coe.mp hy)
    subst y
    have hq_mem : q ∈ (((insert q R).erase i : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
      simp [Finset.mem_erase, Finset.mem_insert]
      exact fun h => hqR (h ▸ hAR hiA)
    exact Set.mem_add.mpr ⟨u, hu, q, hq_mem, hEq⟩
  -- Helper: extract `WeakComponentBound K R q J` from `W J`:
  have hweak_of_crit : ∀ J ∈ compVertexSets HR, W J →
      WeakComponentBound K R q J := fun J hJ hcrit => hW_bound J hJ (hCase2_R J hJ) hcrit
  -- Helper: extract `StrictComponentBound K R q J` from `S J`:
  have hstrict_of_crit : ∀ J ∈ compVertexSets HR, S J →
      StrictComponentBound K R q J := fun J hJ hcrit => hS_bound J hJ (hCase2_R J hJ) hcrit
  -- Helper: `m(R ∪ {q}) ≤ V_μ(R ∪ {q})` when every `J ∈ compVertexSets HR` satisfies `W`:
  have hweak_R : (∀ J ∈ compVertexSets HR, W J) →
      (minLights K ((insert q R : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) : ℝ) ≤
        translateEnvelope μ ((insert q R : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    intro hAllW
    have hfin : ∀ F : Finset (Fin d → ℝ), (F : Set (Fin d → ℝ)) ⊆ interior K →
        ∑ _t ∈ F, ((R.card : ℝ) / 2) ≤
          (((F + R).filter (fun x => x ∉ interior K + (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))).card : ℝ) := by
      intro F hF
      have hbi_sub : Comps.biUnion (fun J => activeOutputs K R q J F) ⊆
          (F + R).filter (fun x => x ∉ interior K + (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨J, hJ, hxJ⟩
        rcases Finset.mem_image.mp hJ with ⟨c, _, rfl⟩
        exact hact_subset_FR (Finset.filter_subset _ _) F hF hxJ
      have hcard_le : (∑ J ∈ Comps, (activeOutputs K R q J F).card) ≤
          ((F + R).filter (fun x => x ∉ interior K + (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))).card := by
        rw [← Finset.card_biUnion (fun J₁ h1 J₂ h2 hne => by
          rcases Finset.mem_image.mp h1 with ⟨c₁, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨c₂, _, rfl⟩
          exact hact_disj (fun h => hne (congrArg compOf h)) Finset.Subset.rfl Finset.Subset.rfl F hF)]
        exact Finset.card_le_card hbi_sub
      have hsum_ge : ((R.card : ℝ) / 2) * (F.card : ℝ) ≤
          ∑ J ∈ Comps, ((activeOutputs K R q J F).card : ℝ) := by
        have hR_sum : ((R.card : ℝ) / 2) * (F.card : ℝ) = ∑ J ∈ Comps, ((J.card : ℝ) / 2) * (F.card : ℝ) := by
          rw [← Finset.sum_mul, ← Finset.sum_div]
          congr 2; exact_mod_cast hComps_sum_card.symm
        rw [hR_sum]
        refine Finset.sum_le_sum fun J hJ => ?_
        rcases Finset.mem_image.mp hJ with ⟨c, _, rfl⟩
        exact hweak_of_crit (compOf c) (hcompOf_mem c) (hAllW _ (hcompOf_mem c)) F hF
      have hcard_leR : (∑ J ∈ Comps, ((activeOutputs K R q J F).card : ℝ)) ≤
          (((F + R).filter (fun x => x ∉ interior K + (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))).card : ℝ) := by
        exact_mod_cast hcard_le
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact hsum_ge.trans hcard_leR
    have hfin_const : (Set.range (fun _ : Fin d → ℝ => (R.card : ℝ) / 2)).Finite :=
      (Set.finite_singleton ((R.card : ℝ) / 2)).subset (by rintro _ ⟨_, rfl⟩; rfl)
    have hred := lemma_finite_reduction hd hK hQ_front hR_front hDisj_qR μ hμ
      (fun _ => (R.card : ℝ) / 2) measurable_const hfin_const hfin
    have hint_eq : (∫ _t in interior K, ((R.card : ℝ) / 2) ∂μ) = (R.card : ℝ) / 2 := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hμ]
      simp
    have hV1 : translateEnvelope μ (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) = 1 := by
      simpa using translateEnvelope_singleton μ q
    have hunion_eq : (({q} ∪ R : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) =
        ((insert q R : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
      ext x; simp
    have hle := hred.2
    rw [hint_eq, hV1, hunion_eq] at hle
    rw [hmR]
    rcases hReven with ⟨m, hm⟩
    have hm_cast : ((R.card / 2 + 1 : ℕ) : ℝ) = (R.card : ℝ) / 2 + 1 := by
      have : R.card / 2 = m := by dsimp only [R] at hm ⊢; omega
      rw [this, hm]; push_cast; ring
    linarith
  refine ⟨hReven, hcomp_props, fun hAllW => hlift_weak (hweak_R hAllW), ?_⟩
  -- Part C: Strict bound under `StrictnessHypotheses K Z μ`!
  intro hAllS hStrictZ
  have hAllW : ∀ J ∈ compVertexSets HR, W J := fun J hJ => hSW J hJ (hAllS J hJ)
  refine hlift_strict hStrictZ (hweak_R hAllW) ?_
  intro hStrictR
  rcases hStrictR with ⟨hConvR, ⟨x0, hx0, y0, hy0, hxy0⟩, hSupp⟩
  -- `R` must be nonempty (else `insert q R = {q}` has no compatible pair!).
  have hRne : R.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    dsimp only [R] at hemp
    rw [hemp] at hx0 hy0
    have h1 : x0 = q := Finset.mem_singleton.mp hx0
    have h2 : y0 = q := Finset.mem_singleton.mp hy0
    exact hxy0.1 (h1.trans h2.symm)
  by_cases hND : NonDomination K (insert q R) R
  · -- Non-domination holds on `R`: pick any component `c₁` of `HR` and combine strict on `c₁` with weak on `c ≠ c₁`!
    obtain ⟨r0, hr0⟩ := hRne
    let c₁ : HR.ConnectedComponent := HR.connectedComponentMk ⟨r0, hr0⟩
    let J₁ := compOf c₁
    have hJ₁_mem : J₁ ∈ Comps := Finset.mem_image_of_mem compOf (Finset.mem_univ c₁)
    have hStrictJ₁ := (hstrict_of_crit J₁ (hcompOf_mem c₁) (hAllS J₁ (hcompOf_mem c₁))).2
      (by convert hConvR) ⟨x0, by simpa using hx0, y0, by simpa using hy0, hxy0⟩
      (by intro i hi a ha hai; exact hND i hi a (by simpa using ha) hai)
    rcases hStrictJ₁ with ⟨Ω, hΩopen, hΩsub, hΩne, cJ, hcJpos, hgain⟩
    let ψ : (Fin d → ℝ) → ℝ := fun t => (R.card : ℝ) / 2 + if t ∈ Ω then cJ else 0
    have hψ_meas : Measurable ψ :=
      measurable_const.add (Measurable.ite hΩopen.measurableSet measurable_const measurable_const)
    have hψ_fin : (Set.range ψ).Finite := by
      refine ((Set.finite_singleton ((R.card : ℝ) / 2)).union
        (Set.finite_singleton ((R.card : ℝ) / 2 + cJ))).subset ?_
      rintro _ ⟨t, rfl⟩
      dsimp only [ψ]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl (Set.mem_singleton_iff.mpr (by ring))
    have hfin : ∀ F : Finset (Fin d → ℝ), (F : Set (Fin d → ℝ)) ⊆ interior K →
        ∑ t ∈ F, ψ t ≤
          (((F + R).filter (fun x => x ∉ interior K + (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))).card : ℝ) := by
      intro F hF
      let S₁ := activeOutputs K R q J₁ F ∪ exclusiveInactiveOutputs K R q J₁ F Ω
      let Srest := (Comps.erase J₁).biUnion (fun J => activeOutputs K R q J F)
      have hdisj_1_rest : Disjoint S₁ Srest := by
        rw [Finset.disjoint_right]
        intro x hxrest hx1
        rcases Finset.mem_biUnion.mp hxrest with ⟨J, hJer, hxJ⟩
        have hJne1 : J ≠ J₁ := (Finset.mem_erase.mp hJer).1
        rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hJer) with ⟨c, _, rfl⟩
        have hcne : c₁ ≠ c := fun h => hJne1 (congrArg compOf h.symm)
        rcases Finset.mem_union.mp hx1 with ha | he
        · exact Finset.disjoint_left.mp (hact_disj hcne Finset.Subset.rfl Finset.Subset.rfl F hF) ha hxJ
        · exact Finset.disjoint_left.mp (hexcl_disj_act Ω hcne F hF) he hxJ
      have hsub_FR : S₁ ∪ Srest ⊆
          (F + R).filter (fun x => x ∉ interior K + (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) := by
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | hrest
        · rcases Finset.mem_union.mp h1 with ha | he
          · exact hact_subset_FR (Finset.filter_subset _ _) F hF ha
          · exact hexcl_subset_FR (Finset.filter_subset _ _) Ω F he
        · rcases Finset.mem_biUnion.mp hrest with ⟨J, hJer, hxJ⟩
          rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hJer) with ⟨c, _, rfl⟩
          exact hact_subset_FR (Finset.filter_subset _ _) F hF hxJ
      have hcard_split : S₁.card + ∑ J ∈ Comps.erase J₁, (activeOutputs K R q J F).card ≤
          ((F + R).filter (fun x => x ∉ interior K + (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))).card := by
        have h1 : Srest.card = ∑ J ∈ Comps.erase J₁, (activeOutputs K R q J F).card := by
          refine Finset.card_biUnion fun Jₐ hₐ J_b h_b hne => ?_
          rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hₐ) with ⟨cₐ, _, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_of_mem_erase h_b) with ⟨c_b, _, rfl⟩
          exact hact_disj (fun h => hne (congrArg compOf h)) Finset.Subset.rfl Finset.Subset.rfl F hF
        rw [← h1, ← Finset.card_union_of_disjoint hdisj_1_rest]
        exact Finset.card_le_card hsub_FR
      have hsum_ψ : ∑ t ∈ F, ψ t = ((R.card : ℝ) / 2) * (F.card : ℝ) +
          cJ * ((F.filter (fun t => t ∈ Ω)).card : ℝ) := by
        simp only [ψ, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_ite, Finset.sum_const_zero, add_zero]
        ring
      have hsum_R : ((R.card : ℝ) / 2) * (F.card : ℝ) =
          ((J₁.card : ℝ) / 2) * (F.card : ℝ) +
          ∑ J ∈ Comps.erase J₁, ((J.card : ℝ) / 2) * (F.card : ℝ) := by
        have hsplit := Finset.add_sum_erase Comps (fun J => ((J.card : ℝ) / 2) * (F.card : ℝ)) hJ₁_mem
        rw [hsplit, ← Finset.sum_mul, ← Finset.sum_div]
        congr 2; exact_mod_cast hComps_sum_card.symm
      have hrest_ge : ∑ J ∈ Comps.erase J₁, ((J.card : ℝ) / 2) * (F.card : ℝ) ≤
          ∑ J ∈ Comps.erase J₁, ((activeOutputs K R q J F).card : ℝ) := by
        refine Finset.sum_le_sum fun J hJer => ?_
        rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hJer) with ⟨c, _, rfl⟩
        exact hweak_of_crit (compOf c) (hcompOf_mem c) (hAllW _ (hcompOf_mem c)) F hF
      have h1_ge : ((J₁.card : ℝ) / 2) * (F.card : ℝ) +
          cJ * ((F.filter (fun t => t ∈ Ω)).card : ℝ) ≤ (S₁.card : ℝ) := by
        refine (hgain F hF).trans (le_of_eq ?_)
        congr 1; congr 1
        ext x; simp [S₁]
      have hcard_splitR : (S₁.card : ℝ) + ∑ J ∈ Comps.erase J₁, ((activeOutputs K R q J F).card : ℝ) ≤
          (((F + R).filter (fun x => x ∉ interior K + (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))).card : ℝ) := by
        exact_mod_cast hcard_split
      linarith
    have hred := lemma_finite_reduction hd hK hQ_front hR_front hDisj_qR μ hμ ψ hψ_meas hψ_fin hfin
    have hint_ψ : (∫ t in interior K, ψ t ∂μ) = (R.card : ℝ) / 2 + cJ * (μ Ω).toReal := by
      have h1 : IntegrableOn (fun _ : Fin d → ℝ => (R.card : ℝ) / 2) (interior K) μ :=
        integrableOn_const (by simp)
      have h2 : IntegrableOn (fun t : Fin d → ℝ => if t ∈ Ω then cJ else 0) (interior K) μ := by
        have hI : Integrable (Set.indicator Ω (fun _ : Fin d → ℝ => cJ)) (μ.restrict (interior K)) :=
          (integrable_const cJ).indicator hΩopen.measurableSet
        refine hI.congr (Filter.Eventually.of_forall fun t => ?_)
        simp [Set.indicator]
      change (∫ t in interior K, ((R.card : ℝ) / 2 + if t ∈ Ω then cJ else 0) ∂μ) = _
      rw [MeasureTheory.integral_add h1 h2, MeasureTheory.setIntegral_const, smul_eq_mul,
        Measure.real, hμ, ENNReal.toReal_one, one_mul]
      congr 1
      have hind : (fun t : Fin d → ℝ => if t ∈ Ω then cJ else 0) = Ω.indicator (fun _ => cJ) := by
        ext t; simp [Set.indicator]
      rw [hind, MeasureTheory.integral_indicator hΩopen.measurableSet, MeasureTheory.setIntegral_const,
        smul_eq_mul, mul_comm, Measure.real, Measure.restrict_apply hΩopen.measurableSet,
        Set.inter_eq_left.mpr hΩsub]
    have hμΩ_pos : 0 < (μ Ω).toReal :=
      ENNReal.toReal_pos (hSupp Ω hΩopen hΩsub hΩne).ne' (measure_ne_top μ Ω)
    have hV1 : translateEnvelope μ (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) = 1 := by
      simpa using translateEnvelope_singleton μ q
    have hunion_eq : (({q} ∪ R : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) =
        ((insert q R : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by ext x; simp
    have hle := hred.2
    rw [hint_ψ, hV1, hunion_eq] at hle
    rw [hmR]
    rcases hReven with ⟨m, hm⟩
    have hm_cast : ((R.card / 2 + 1 : ℕ) : ℝ) = (R.card : ℝ) / 2 + 1 := by
      have : R.card / 2 = m := by dsimp only [R] at hm ⊢; omega
      rw [this, hm]; push_cast; ring
    nlinarith
  · -- Domination exists on `R`: apply ONE dominated-leaf step (`lemma_leaf_part1` or `lemma_leaf_part2`)!
    unfold NonDomination at hND
    push Not at hND
    rcases hND with ⟨i, hiR, a, haZ', hai, hdom⟩
    rcases Finset.mem_insert.mp haZ' with rfl | haR
    · -- `a = q`: `lemma_leaf_part1` closes immediately!
      exact lemma_leaf_part1 hd hK hR_front hq hqR hTF_R μ hμ
        ⟨hConvR, ⟨x0, hx0, y0, hy0, hxy0⟩, hSupp⟩ hiR hdom
    · -- `a ∈ R`: apply `lemma_leaf_part2` to `(R, q, a, i)`!
      have hleaf := lemma_leaf_part2 hd hK hR_front hq hqR hTF_R ⟨MR, hMR⟩ hmR haR hiR hai hdom
      rcases hleaf with ⟨_, hai_compat, hai_unblk, _, hPM_R', hmR', hvol_drop, hsparse_pers⟩
      let R' : Finset (Fin d → ℝ) := (R.erase a).erase i
      have hdrop := hvol_drop μ hμ ⟨hConvR, ⟨x0, hx0, y0, hy0, hxy0⟩, hSupp⟩
      -- Show `a` and `i` belong to the SAME connected component `c₀` of `HR`!
      let c₀ : HR.ConnectedComponent := HR.connectedComponentMk ⟨i, hiR⟩
      let J₀ := compOf c₀
      have hJ₀_mem : J₀ ∈ Comps := Finset.mem_image_of_mem compOf (Finset.mem_univ c₀)
      have hai_HR : HR.Adj ⟨a, haR⟩ ⟨i, hiR⟩ := ⟨hai_compat, by simpa using hai_unblk⟩
      have haJ₀ : a ∈ J₀ := Finset.mem_filter.mpr ⟨haR, haR,
        SimpleGraph.ConnectedComponent.sound hai_HR.reachable⟩
      have hiJ₀ : i ∈ J₀ := Finset.mem_filter.mpr ⟨hiR, hiR, rfl⟩
      -- Prove the weak bound `m(R' ∪ {q}) ≤ V_μ(R' ∪ {q})`!
      let J₀' : Finset (Fin d → ℝ) := (J₀.erase a).erase i
      have hR'_front : (R' : Set (Fin d → ℝ)) ⊆ frontier K :=
        (Finset.coe_subset.mpr ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))).trans hR_front
      have hqR' : q ∉ R' := fun h => hqR (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have hDisj_qR' : Disjoint ({q} : Finset (Fin d → ℝ)) R' := by simpa using hqR'
      have hJ₀'_sub_R' : J₀' ⊆ R' := fun x hx =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1,
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))).1⟩⟩
      have hJ₀'_even : Even J₀'.card := by
        have ⟨_, hJ₀_even, _, _⟩ := hcomp_props J₀ (hcompOf_mem c₀)
        have h1 : i ∈ J₀.erase a := Finset.mem_erase.mpr ⟨hai.symm, hiJ₀⟩
        have hcard : J₀'.card + 2 = J₀.card := by
          have hc1 := Finset.card_erase_add_one h1
          have hc2 := Finset.card_erase_add_one haJ₀
          dsimp only [J₀']
          omega
        rcases hJ₀_even with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      -- Weak component bound on `J₀'` (relative to `R'`):
      have hweak_J₀' : WeakComponentBound K R' q J₀' := by
        by_cases hJ₀'_ne : J₀'.Nonempty
        · exact hW_leaf J₀ (hcompOf_mem c₀) (hCase2_R J₀ (hcompOf_mem c₀))
            (hAllW J₀ (hcompOf_mem c₀)) (hcomp_props J₀ (hcompOf_mem c₀)).2.1
            (hcomp_props J₀ (hcompOf_mem c₀)).2.2.1
            a haJ₀ i hiJ₀ hai hdom hJ₀'_ne
        · rw [Finset.not_nonempty_iff_eq_empty] at hJ₀'_ne
          intro F _
          rw [hJ₀'_ne]; simp
      -- For every other component `J ∈ Comps.erase J₀`, `J ⊆ R'` and `activeOutputs K R' q J F = activeOutputs K R q J F`!
      have hact_R'_eq : ∀ A : Finset (Fin d → ℝ), A ⊆ R' → ∀ F : Finset (Fin d → ℝ),
          activeOutputs K R' q A F = activeOutputs K R q A F := by
        intro A hAR' F
        unfold activeOutputs
        congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_product, activeSet, inactiveSet, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hpF, hpA⟩, _, hni⟩
          have hpR : p.2 ∈ R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hAR' hpA))
          exact ⟨⟨hpF, hpA⟩, hpR, fun h => hni ⟨hAR' hpA, h.2⟩⟩
        · rintro ⟨⟨hpF, hpA⟩, _, hni⟩
          exact ⟨⟨hpF, hpA⟩, hAR' hpA, fun h => hni
            ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hAR' hpA)), h.2⟩⟩
      have hR'_card_sum : J₀'.card + ∑ J ∈ Comps.erase J₀, J.card = R'.card := by
        have h1 : i ∈ J₀.erase a := Finset.mem_erase.mpr ⟨hai.symm, hiJ₀⟩
        have h2 : i ∈ R.erase a := Finset.mem_erase.mpr ⟨hai.symm, hiR⟩
        have hJ₀c : J₀'.card + 2 = J₀.card := by
          have := Finset.card_erase_add_one h1; have := Finset.card_erase_add_one haJ₀
          dsimp only [J₀']; omega
        have hRc : R'.card + 2 = R.card := by
          have := Finset.card_erase_add_one h2; have := Finset.card_erase_add_one haR
          dsimp only [R']; omega
        have hsplit := Finset.add_sum_erase Comps Finset.card hJ₀_mem
        omega
      have hfin_R' : ∀ F : Finset (Fin d → ℝ), (F : Set (Fin d → ℝ)) ⊆ interior K →
          ∑ _t ∈ F, ((R'.card : ℝ) / 2) ≤
            (((F + R').filter (fun x => x ∉ interior K + (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))).card : ℝ) := by
        intro F hF
        let S₀ := activeOutputs K R' q J₀' F
        let Srest := (Comps.erase J₀).biUnion (fun J => activeOutputs K R' q J F)
        have hother_sub_R' : ∀ J ∈ Comps.erase J₀, J ⊆ R' := by
          intro J hJer x hxJ
          have hdisj := hComps_disj J (Finset.mem_of_mem_erase hJer) J₀ hJ₀_mem (Finset.mem_erase.mp hJer).1
          have hxR : x ∈ R := by
            rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hJer) with ⟨c, _, rfl⟩
            exact (Finset.mem_filter.mp hxJ).1
          refine Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdisj hxJ (h ▸ hiJ₀),
            Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdisj hxJ (h ▸ haJ₀), hxR⟩⟩
        have hdisj_0_rest : Disjoint S₀ Srest := by
          rw [Finset.disjoint_right]
          intro x hxrest hx0
          rcases Finset.mem_biUnion.mp hxrest with ⟨J, hJer, hxJ⟩
          have hJne0 : J ≠ J₀ := (Finset.mem_erase.mp hJer).1
          rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hJer) with ⟨c, _, rfl⟩
          dsimp only [S₀] at hx0
          rw [hact_R'_eq J₀' hJ₀'_sub_R' F] at hx0
          rw [hact_R'_eq (compOf c) (hother_sub_R' (compOf c) hJer) F] at hxJ
          exact Finset.disjoint_left.mp
            (hact_disj (fun h => hJne0 (congrArg compOf h.symm))
              ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) Finset.Subset.rfl F hF) hx0 hxJ
        have hsub_FR' : S₀ ∪ Srest ⊆
            (F + R').filter (fun x => x ∉ interior K + (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) := by
          have hsub_one : ∀ A : Finset (Fin d → ℝ), A ⊆ R' → activeOutputs K R' q A F ⊆
              (F + R').filter (fun x => x ∉ interior K + (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) := by
            intro A hAR' x hx
            rcases mem_activeOutputs.mp hx with ⟨t, htF, j, hjA, hjact, rfl⟩
            have hTF_R' : IsTriangleFree (compatGraph K R') := fun u1 u2 u3 h1 h2 h3 =>
              hTF_R ⟨u1.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase u1.2)⟩
                ⟨u2.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase u2.2)⟩
                ⟨u3.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase u3.2)⟩ h1 h2 h3
            have hdig := lemma_midpoint_digraph hd hK hQ_front hR'_front hDisj_qR' hTF_R' hF
            exact Finset.mem_filter.mpr ⟨Finset.add_mem_add htF (hAR' hjA), hdig.1 t htF j hjact⟩
          intro x hx
          rcases Finset.mem_union.mp hx with h0 | hrest
          · exact hsub_one J₀' hJ₀'_sub_R' h0
          · rcases Finset.mem_biUnion.mp hrest with ⟨J, hJer, hxJ⟩
            exact hsub_one J (hother_sub_R' J hJer) hxJ
        have hcard_le : S₀.card + ∑ J ∈ Comps.erase J₀, (activeOutputs K R' q J F).card ≤
            ((F + R').filter (fun x => x ∉ interior K + (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))).card := by
          have h1 : Srest.card = ∑ J ∈ Comps.erase J₀, (activeOutputs K R' q J F).card := by
            refine Finset.card_biUnion fun Jₐ hₐ J_b h_b hne => ?_
            change Disjoint (activeOutputs K R' q Jₐ F) (activeOutputs K R' q J_b F)
            rw [hact_R'_eq Jₐ (hother_sub_R' Jₐ hₐ) F, hact_R'_eq J_b (hother_sub_R' J_b h_b) F]
            rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hₐ) with ⟨cₐ, _, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_of_mem_erase h_b) with ⟨c_b, _, rfl⟩
            exact hact_disj (fun h => hne (congrArg compOf h)) Finset.Subset.rfl Finset.Subset.rfl F hF
          rw [← h1, ← Finset.card_union_of_disjoint hdisj_0_rest]
          exact Finset.card_le_card hsub_FR'
        have hsum_R' : ((R'.card : ℝ) / 2) * (F.card : ℝ) =
            ((J₀'.card : ℝ) / 2) * (F.card : ℝ) +
            ∑ J ∈ Comps.erase J₀, ((J.card : ℝ) / 2) * (F.card : ℝ) := by
          rw [← Finset.sum_mul, ← Finset.sum_div, ← add_mul, ← add_div]
          congr 2; exact_mod_cast hR'_card_sum.symm
        have hrest_ge : ∑ J ∈ Comps.erase J₀, ((J.card : ℝ) / 2) * (F.card : ℝ) ≤
            ∑ J ∈ Comps.erase J₀, ((activeOutputs K R' q J F).card : ℝ) := by
          refine Finset.sum_le_sum fun J hJer => ?_
          rw [hact_R'_eq J (hother_sub_R' J hJer) F]
          rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hJer) with ⟨c, _, rfl⟩
          exact hweak_of_crit (compOf c) (hcompOf_mem c) (hAllW _ (hcompOf_mem c)) F hF
        have h0_ge := hweak_J₀' F hF
        have hcard_leR : (S₀.card : ℝ) + ∑ J ∈ Comps.erase J₀, ((activeOutputs K R' q J F).card : ℝ) ≤
            (((F + R').filter (fun x => x ∉ interior K + (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))).card : ℝ) := by
          exact_mod_cast hcard_le
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        linarith
      have hfin_const' : (Set.range (fun _ : Fin d → ℝ => (R'.card : ℝ) / 2)).Finite :=
        (Set.finite_singleton ((R'.card : ℝ) / 2)).subset (by rintro _ ⟨_, rfl⟩; rfl)
      have hred' := lemma_finite_reduction hd hK hQ_front hR'_front hDisj_qR' μ hμ
        (fun _ => (R'.card : ℝ) / 2) measurable_const hfin_const' hfin_R'
      have hint' : (∫ _t in interior K, ((R'.card : ℝ) / 2) ∂μ) = (R'.card : ℝ) / 2 := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hμ]; simp
      have hV1 : translateEnvelope μ (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) = 1 := by
        simpa using translateEnvelope_singleton μ q
      have hunion' : (({q} ∪ R' : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) =
          ((insert q R' : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by ext x; simp
      have hle' := hred'.2
      rw [hint', hV1, hunion'] at hle'
      have h2 : i ∈ R.erase a := Finset.mem_erase.mpr ⟨hai.symm, hiR⟩
      have hRc : R'.card + 2 = R.card := by
        have := Finset.card_erase_add_one h2; have := Finset.card_erase_add_one haR
        dsimp only [R']; omega
      rw [hmR]
      rcases hReven with ⟨m, hm⟩
      have hm_cast : ((R.card / 2 + 1 : ℕ) : ℝ) = (R'.card : ℝ) / 2 + 2 := by
        have : R.card / 2 = m := by dsimp only [R] at hm ⊢; omega
        have hR'c : (R'.card : ℝ) = (R.card : ℝ) - 2 := by
          have : (R'.card : ℝ) + 2 = (R.card : ℝ) := by exact_mod_cast hRc
          linarith
        rw [this, hR'c, hm]; push_cast; ring
      linarith

/-- **Theorem 1.4(2) restricted to the allowed-edge vertex cover criterion (`Theorem 1.5`):**
independent of `SidesWeak` / `SidesStrict`, used directly by `theorem_1_1_part2_proof`. -/
private theorem theorem_1_4_part2_vcover (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqC : q ∉ C)
    (hTF : IsTriangleFree (compatGraph K C))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1)
    (hNoE : ¬ ∃ v ∈ geExposableFinset K C, AreCompatible K q v)
    (hmNe : minLights K ((insert q C : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ≠
      minLights K (C : Set (Fin d → ℝ)))
    (hPM : HasPerfectMatching (unblockedGraph K {q} (geRemainderFinset K C))) :
    let Z : Finset (Fin d → ℝ) := insert q C
    let R := geRemainderFinset K C
    let HR := unblockedGraph K {q} R
    Even R.card ∧
    (∀ J ∈ compVertexSets HR,
      J.Nonempty ∧ Even J.card ∧ HasPerfectMatching (unblockedGraph K {q} J) ∧
      ∀ u : J, ∃ v : J, (unblockedGraph K {q} J).Adj u v) ∧
    ((∀ J ∈ compVertexSets HR, SatisfiesVcoverCriterion K q J) →
      (minLights K (Z : Set (Fin d → ℝ)) : ℝ) ≤ translateEnvelope μ (Z : Set (Fin d → ℝ))) ∧
    ((∀ J ∈ compVertexSets HR, SatisfiesVcoverCriterion K q J) →
      StrictnessHypotheses K Z μ →
      (minLights K (Z : Set (Fin d → ℝ)) : ℝ) < translateEnvelope μ (Z : Set (Fin d → ℝ))) := by
  intro Z R HR
  have hNoE' : ∀ v ∈ geExposableFinset K C, ¬ AreCompatible K q v := fun v hv hc => hNoE ⟨v, hv, hc⟩
  obtain ⟨_, _, hmR, _, _⟩ := decomp_step2_reduce_to_R hd hK hC hq hqC hTF hNoE' hmNe μ hμ
  have hRC : R ⊆ C := fun x hx => by
    simp only [R, geRemainderFinset, Finset.mem_filter] at hx; exact hx.1
  have hR_front : (R : Set (Fin d → ℝ)) ⊆ frontier K := (Finset.coe_subset.mpr hRC).trans hC
  have hqR : q ∉ R := fun h => hqC (hRC h)
  have hTF_R : IsTriangleFree (compatGraph K R) := fun a b c h1 h2 h3 =>
    hTF ⟨a.1, hRC a.2⟩ ⟨b.1, hRC b.2⟩ ⟨c.1, hRC c.2⟩ h1 h2 h3
  exact theorem_1_4_part2_gen hd hK hC hq hqC hTF μ hμ hNoE hmNe hPM
    (SatisfiesVcoverCriterion K q) (SatisfiesVcoverCriterion K q)
    (fun _ _ h => h)
    (fun _ _ hC2 hVC => ((theorem_1_5_proof hd hK hC2).1 hVC).1)
    (fun _ _ hC2 hVC => (theorem_1_5_proof hd hK hC2).1 hVC)
    (fun J hJ hC2 hVC hJeven _ a haJ i hiJ hai hdom _ => by
      have hJR : J ⊆ R := by rcases hJ with ⟨c, hc⟩; exact fun x hx => ((hc x).mp hx).1
      have hleaf := lemma_leaf_part2 hd hK hR_front hq hqR hTF_R hPM hmR (hJR haJ) (hJR hiJ) hai hdom
      obtain ⟨B, hSp, _⟩ := vcover_imp_sparse_barrier hd hK hC2 hVC
      obtain ⟨B', X', hSp'⟩ := hleaf.2.2.2.2.2.2.2 J false B ∅ hJR haJ hiJ hSp
      let R' := (R.erase a).erase i
      let J' := (J.erase a).erase i
      have hR'_front : (R' : Set (Fin d → ℝ)) ⊆ frontier K :=
        (Finset.coe_subset.mpr ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))).trans hR_front
      have hqR' : q ∉ R' := fun h => hqR (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have hTF_R' : IsTriangleFree (compatGraph K R') := fun u1 u2 u3 h1 h2 h3 =>
        hTF_R ⟨u1.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase u1.2)⟩
          ⟨u2.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase u2.2)⟩
          ⟨u3.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase u3.2)⟩ h1 h2 h3
      have hJ'_sub : J' ⊆ R' := fun x hx =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1,
            hJR (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))⟩⟩
      have hJ'_even : Even J'.card := by
        have h1 : i ∈ J.erase a := Finset.mem_erase.mpr ⟨hai.symm, hiJ⟩
        have hcard : J'.card + 2 = J.card := by
          have := Finset.card_erase_add_one h1; have := Finset.card_erase_add_one haJ
          dsimp only [J']; omega
        rcases hJeven with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      exact prop_sparse_weak_general hd hK hR'_front hq hqR' hTF_R' hJ'_sub hJ'_even hSp')

/-- **Theorem 1.1(2) (`\label{thm:polytopes}` part 2):** When any three pairwise compatible
vertices of `P` include both `q` and `y`, `I(P) ≤ 2^d` with equality iff `P` is a parallelotope. -/
theorem theorem_1_1_part2_proof (hd : 1 ≤ d) {P : Set (Fin d → ℝ)}
    (hP : IsConvexBody P) (hPoly : IsPolytope P)
    {q y : Fin d → ℝ} (hq : q ∈ P.extremePoints ℝ) (hy : y ∈ P.extremePoints ℝ) (hyq : y ≠ q)
    (hTri : ∀ a ∈ P.extremePoints ℝ, ∀ b ∈ P.extremePoints ℝ, ∀ c ∈ P.extremePoints ℝ,
      AreCompatible P a b → AreCompatible P b c → AreCompatible P a c →
        (q = a ∨ q = b ∨ q = c) ∧ (y = a ∨ y = b ∨ y = c)) :
    illuminationNumber P ≤ 2 ^ d ∧
      (illuminationNumber P = 2 ^ d ↔ IsParallelotope P) := by
  -- Extract finite vertex set `Z = ext(P)` and `C = Z.erase q`:
  rcases hPoly with ⟨S, hPS⟩
  have hExt_sub_S : P.extremePoints ℝ ⊆ (S : Set (Fin d → ℝ)) := by
    rw [hPS]; exact extremePoints_convexHull_subset
  have hExt_fin : (P.extremePoints ℝ).Finite := S.finite_toSet.subset hExt_sub_S
  let Z : Finset (Fin d → ℝ) := hExt_fin.toFinset
  have hZ_coe : (Z : Set (Fin d → ℝ)) = P.extremePoints ℝ := hExt_fin.coe_toFinset
  have hZ_front : (Z : Set (Fin d → ℝ)) ⊆ frontier P := by
    rw [hZ_coe]; exact HadwigerNoTriple.IsConvexBody.extremePoints_subset_frontier hd hP
  have hqZ : q ∈ Z := hExt_fin.mem_toFinset.mpr hq
  let C : Finset (Fin d → ℝ) := Z.erase q
  have hC_front : (C : Set (Fin d → ℝ)) ⊆ frontier P :=
    (Finset.coe_subset.mpr (Finset.erase_subset q Z)).trans hZ_front
  have hq_front : q ∈ frontier P := hZ_front (Finset.mem_coe.mpr hqZ)
  have hqC : q ∉ C := Finset.notMem_erase q Z
  have hIns_eq : insert q C = Z := Finset.insert_erase hqZ
  have hTF_C : IsTriangleFree (compatGraph P C) := by
    intro a b c hab hbc hac
    have ha_ext : a.1 ∈ P.extremePoints ℝ := hZ_coe ▸ Finset.mem_coe.mpr (Finset.mem_of_mem_erase a.2)
    have hb_ext : b.1 ∈ P.extremePoints ℝ := hZ_coe ▸ Finset.mem_coe.mpr (Finset.mem_of_mem_erase b.2)
    have hc_ext : c.1 ∈ P.extremePoints ℝ := hZ_coe ▸ Finset.mem_coe.mpr (Finset.mem_of_mem_erase c.2)
    have hq_in := (hTri a.1 ha_ext b.1 hb_ext c.1 hc_ext hab hbc hac).1
    rcases hq_in with h | h | h
    · exact (Finset.mem_erase.mp a.2).1 h.symm
    · exact (Finset.mem_erase.mp b.2).1 h.symm
    · exact (Finset.mem_erase.mp c.2).1 h.symm
  -- Normalized Lebesgue measure `μ` on `interior P`:
  obtain ⟨μ, hμ_prob, hμ_int, hμ_supp, hμ_vol⟩ := exists_lebesgue_prob_measure hP
  obtain ⟨hV_eq_vol, hV_le_2d⟩ := hμ_vol Z hZ_front
  -- `I(P) = m(Z)`:
  have hI_eq_mZ : illuminationNumber P = minLights P (Z : Set (Fin d → ℝ)) := by
    rw [illuminationNumber_eq_nt, minLights_eq_nt, hZ_coe]
    exact (HadwigerNoTriple.minLights_extremePoints_eq_illuminationNumber hd hP ⟨S, hPS⟩).symm
  have hConvZ : InConvexPosition Z := extremePoints_inConvexPosition hP.1 Z (by rw [hZ_coe])
  -- Every supported pair `{u, v}` of `q` in `C` contains `y`, so EVERY component `J` of `H[R]`
  -- satisfies `SatisfiesVcoverCriterion P q J` (hence BOTH weak and strict-capable criteria)!
  have hAll_vcover : ∀ J ∈ compVertexSets (unblockedGraph P {q} (geRemainderFinset P C)),
      SatisfiesVcoverCriterion P q J := by
    intro J ⟨c, hc⟩
    have hJR : J ⊆ geRemainderFinset P C := fun x hx => ((hc x).mp hx).1
    have hJC : J ⊆ C := by
      intro x hx
      have hxR := hJR hx
      simp only [geRemainderFinset, Finset.mem_filter] at hxR
      exact hxR.1
    have hJne : J.Nonempty := by
      obtain ⟨u, hu⟩ := c.nonempty_supp
      exact ⟨u.1, (hc u.1).mpr ⟨u.2, hu⟩⟩
    by_cases hyJ : y ∈ J
    · refine ⟨⟨y, hyJ⟩, fun u v huv => ?_⟩
      have hu_ext : u.1 ∈ P.extremePoints ℝ := hZ_coe ▸ Finset.mem_coe.mpr (Finset.mem_of_mem_erase (hJC u.2))
      have hv_ext : v.1 ∈ P.extremePoints ℝ := hZ_coe ▸ Finset.mem_coe.mpr (Finset.mem_of_mem_erase (hJC v.2))
      rcases huv with ⟨huv_ne, dir, hdu, hdv, hdq⟩
      have huq : u.1 ≠ q := (Finset.mem_erase.mp (hJC u.2)).1
      have hvq : v.1 ≠ q := (Finset.mem_erase.mp (hJC v.2)).1
      have hy_in := (hTri u.1 hu_ext v.1 hv_ext q hq ⟨huv_ne, dir, hdu, hdv⟩
        ⟨hvq, dir, hdv, hdq⟩ ⟨huq, dir, hdu, hdq⟩).2
      rcases hy_in with h | h | h
      · left; left; exact Subtype.ext h.symm
      · right; left; exact Subtype.ext h.symm
      · exact (hyq h).elim
    · obtain ⟨w0, hw0⟩ := hJne
      refine ⟨⟨w0, hw0⟩, fun u v huv => ?_⟩
      exfalso
      have hu_ext : u.1 ∈ P.extremePoints ℝ := hZ_coe ▸ Finset.mem_coe.mpr (Finset.mem_of_mem_erase (hJC u.2))
      have hv_ext : v.1 ∈ P.extremePoints ℝ := hZ_coe ▸ Finset.mem_coe.mpr (Finset.mem_of_mem_erase (hJC v.2))
      rcases huv with ⟨huv_ne, dir, hdu, hdv, hdq⟩
      have huq : u.1 ≠ q := (Finset.mem_erase.mp (hJC u.2)).1
      have hvq : v.1 ≠ q := (Finset.mem_erase.mp (hJC v.2)).1
      have hy_in := (hTri u.1 hu_ext v.1 hv_ext q hq ⟨huv_ne, dir, hdu, hdv⟩
        ⟨hvq, dir, hdv, hdq⟩ ⟨huq, dir, hdu, hdq⟩).2
      rcases hy_in with h | h | h
      · exact hyJ (h ▸ u.2)
      · exact hyJ (h ▸ v.2)
      · exact hyq h
  -- Deduce `m(Z) ≤ V_μ(Z)` AND `(∃ i ∈ Z, ∃ j ∈ Z, AreCompatible P i j) → m(Z) < V_μ(Z)`!
  have hm_le_V : (minLights P (Z : Set (Fin d → ℝ)) : ℝ) ≤ translateEnvelope μ (Z : Set (Fin d → ℝ)) ∧
      ((∃ i ∈ Z, ∃ j ∈ Z, AreCompatible P i j) →
        (minLights P (Z : Set (Fin d → ℝ)) : ℝ) < translateEnvelope μ (Z : Set (Fin d → ℝ))) := by
    by_cases hCase1 : (∃ v ∈ geExposableFinset P C, AreCompatible P q v) ∨
        minLights P (Z : Set (Fin d → ℝ)) = minLights P (C : Set (Fin d → ℝ)) ∨
        ¬ HasPerfectMatching (unblockedGraph P {q} (geRemainderFinset P C))
    · have h1 := theorem_1_4_part1_proof hd hP hC_front hq_front hqC hTF_C μ hμ_int (by simpa [hIns_eq] using hCase1)
      rw [hIns_eq] at h1
      exact ⟨h1.1, fun hcomp => h1.2 ⟨hConvZ, hcomp, hμ_supp⟩⟩
    · push Not at hCase1
      have h2 := theorem_1_4_part2_vcover hd hP hC_front hq_front hqC hTF_C μ hμ_int
        (fun ⟨v, hv, hc⟩ => hCase1.1 v hv hc) (by simpa [hIns_eq] using hCase1.2.1) hCase1.2.2
      dsimp only at h2
      rw [hIns_eq] at h2
      exact ⟨h2.2.2.1 hAll_vcover, fun hcomp => h2.2.2.2 hAll_vcover ⟨hConvZ, hcomp, hμ_supp⟩⟩
  have hI_le : illuminationNumber P ≤ 2 ^ d := by
    rw [hI_eq_mZ]
    have hR : (minLights P (Z : Set (Fin d → ℝ)) : ℝ) ≤ (2 : ℝ) ^ d := hm_le_V.1.trans hV_le_2d
    exact_mod_cast hR
  refine ⟨hI_le, ?_⟩
  constructor
  · intro hEq
    rw [hI_eq_mZ] at hEq
    have hV_eq_2d : HadwigerNoTriple.volRatio P (P.extremePoints ℝ) = (2 : ℝ) ^ d := by
      have hmR : (minLights P (Z : Set (Fin d → ℝ)) : ℝ) = (2 : ℝ) ^ d := by exact_mod_cast hEq
      rw [← hZ_coe, ← hV_eq_vol]
      linarith [hm_le_V.1, hV_le_2d]
    have hVG : HadwigerNoTriple.IsVertexGenerated P :=
      HadwigerNoTriple.volRatio_eq_two_pow_imp_add_eq hP hExt_fin extremePoints_subset hV_eq_2d
    have hIncompat : ∀ w ∈ P.extremePoints ℝ, ¬ HadwigerNoTriple.AreCompatible P q w := by
      intro w hw hcompat
      have hwZ : w ∈ Z := hExt_fin.mem_toFinset.mpr hw
      have hlt := hm_le_V.2 ⟨q, hqZ, w, hwZ, hcompat⟩
      have hmR : (minLights P (Z : Set (Fin d → ℝ)) : ℝ) = (2 : ℝ) ^ d := by exact_mod_cast hEq
      linarith [hV_le_2d]
    exact HadwigerNoTriple.Isolated.theorem_1_5_proof hd hP ⟨S, hPS⟩ hVG ⟨q, hq, hIncompat⟩
  · intro hPar
    rw [illuminationNumber_eq_nt]
    exact HadwigerNoTriple.IsParallelotope.illuminationNumber hd hPar

/-- **Full Theorem 1.1 (`\label{thm:polytopes}`):** Combines `theorem_1_1_part1` and
`theorem_1_1_part2_proof`. -/
theorem theorem_1_1_proof (hd : 1 ≤ d) {P : Set (Fin d → ℝ)}
    (hP : IsConvexBody P) (hPoly : IsPolytope P)
    {q : Fin d → ℝ} (hq : q ∈ P.extremePoints ℝ) :
    (NoLitTriple P (P.extremePoints ℝ \ {q}) → illuminationNumber P ≤ 2 ^ d) ∧
    (∀ y ∈ P.extremePoints ℝ, y ≠ q →
      (∀ a ∈ P.extremePoints ℝ, ∀ b ∈ P.extremePoints ℝ, ∀ c ∈ P.extremePoints ℝ,
        AreCompatible P a b → AreCompatible P b c → AreCompatible P a c →
          (q = a ∨ q = b ∨ q = c) ∧ (y = a ∨ y = b ∨ y = c)) →
      illuminationNumber P ≤ 2 ^ d ∧
        (illuminationNumber P = 2 ^ d ↔ IsParallelotope P)) :=
  ⟨fun hNT => theorem_1_1_part1 hd hP hPoly hq hNT,
   fun y hy hyq hTri => theorem_1_1_part2_proof hd hP hPoly hq hy hyq hTri⟩

end HadwigerCommonVertex.DecompPart2
