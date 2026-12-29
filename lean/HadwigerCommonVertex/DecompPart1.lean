-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerCommonVertex.SparseBarrier

open MeasureTheory Set Finset
open scoped Pointwise ENNReal Classical

@[expose] public section

namespace HadwigerCommonVertex.DecompPart1

open HadwigerCommonVertex.FiniteReduction
open HadwigerCommonVertex.MidpointRoles
open HadwigerCommonVertex.Patches
open HadwigerCommonVertex.GallaiEdmonds
open HadwigerCommonVertex.Integrated
open HadwigerCommonVertex.SparseBarrier

variable {d : ℕ}

private abbrev Pt (n : ℕ) := Fin n → ℝ

private lemma dim_ge_one (hd : 1 ≤ d) :
    1 ≤ Module.finrank ℝ (Pt d) := by
  simpa [Pt] using hd

private lemma compat_symm {K : Set (Pt d)} {x y : Pt d}
    (h : AreCompatible K x y) : AreCompatible K y x := by
  obtain ⟨hne, u, hx, hy⟩ := h
  exact ⟨hne.symm, u, hy, hx⟩

private lemma tf_subset {K : Set (Pt d)} {C A : Finset (Pt d)}
    (hTF : IsTriangleFree (compatGraph K C)) (hAC : A ⊆ C) :
    IsTriangleFree (compatGraph K A) := by
  intro a b c hab hbc hac
  exact hTF ⟨a.1, hAC a.2⟩ ⟨b.1, hAC b.2⟩ ⟨c.1, hAC c.2⟩ hab hbc hac

private lemma front_subset {K : Set (Pt d)} {C A : Finset (Pt d)}
    (hC : (C : Set (Pt d)) ⊆ frontier K) (hAC : A ⊆ C) :
    (A : Set (Pt d)) ⊆ frontier K := by
  intro x hx
  exact hC (hAC hx)

private lemma front_insert {K : Set (Pt d)} {C : Finset (Pt d)} {q : Pt d}
    (hC : (C : Set (Pt d)) ⊆ frontier K) (hq : q ∈ frontier K) :
    ((insert q C : Finset (Pt d)) : Set (Pt d)) ⊆ frontier K := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hq
  · exact hC hx

private lemma convpos_subset {C A : Finset (Pt d)}
    (h : InConvexPosition C) (hAC : A ⊆ C) : InConvexPosition A := by
  intro x hx hmem
  apply h x (hAC hx)
  apply convexHull_mono _ hmem
  intro y hy
  simp only [Finset.mem_coe, Finset.mem_erase] at hy ⊢
  exact ⟨hy.1, hAC hy.2⟩

private lemma convpos_out {C : Finset (Pt d)} (h : InConvexPosition C)
    {x : Pt d} (hx : x ∈ C) :
    x ∉ convexHull ℝ ((C.erase x : Finset (Pt d)) : Set (Pt d)) := by
  intro hm
  apply h x hx
  apply convexHull_mono _ hm
  intro y hy
  simpa only [Finset.mem_coe, Finset.mem_erase] using hy

private lemma mem_geE {K : Set (Pt d)} {C : Finset (Pt d)} {x : Pt d} :
    x ∈ geExposableFinset K C ↔
      x ∈ C ∧ ∃ hx : x ∈ C, (⟨x, hx⟩ : C) ∈ geExposable (compatGraph K C) := by
  simp only [geExposableFinset, Finset.mem_filter]

private lemma mem_geA {K : Set (Pt d)} {C : Finset (Pt d)} {x : Pt d} :
    x ∈ geNeighborsFinset K C ↔
      x ∈ C ∧ ∃ hx : x ∈ C, (⟨x, hx⟩ : C) ∈ geNeighbors (compatGraph K C) := by
  simp only [geNeighborsFinset, Finset.mem_filter]

private lemma mem_geR {K : Set (Pt d)} {C : Finset (Pt d)} {x : Pt d} :
    x ∈ geRemainderFinset K C ↔
      x ∈ C ∧ ∃ hx : x ∈ C, (⟨x, hx⟩ : C) ∈ geRemainder (compatGraph K C) := by
  simp only [geRemainderFinset, Finset.mem_filter]

private lemma mem_inactive {K : Set (Pt d)} {Q A : Finset (Pt d)} {t i : Pt d} :
    i ∈ inactiveSet K Q A t ↔ i ∈ A ∧ ∃ q ∈ Q, Illuminates K (t - q) i := by
  simp only [inactiveSet, Finset.mem_filter]

private lemma mem_active {K : Set (Pt d)} {Q A : Finset (Pt d)} {t i : Pt d} :
    i ∈ activeSet K Q A t ↔ i ∈ A ∧ i ∉ inactiveSet K Q A t := by
  simp only [activeSet, Finset.mem_sdiff]

private lemma env_mono (μ : Measure (Pt d)) [IsProbabilityMeasure μ]
    {A C : Finset (Pt d)} (hAC : A ⊆ C) :
    translateEnvelope μ (A : Set (Pt d)) ≤ translateEnvelope μ (C : Set (Pt d)) := by
  rw [translateEnvelope_eq_nt, translateEnvelope_eq_nt]
  exact HadwigerNoTriple.translateEnvelope_mono μ
    (show (A : Set (Pt d)) ⊆ (C : Set (Pt d)) from fun _ hx => hAC hx)
    C.finite_toSet

private lemma light_mono (hd : 1 ≤ d) {K : Set (Pt d)}
    (hK : IsConvexBody K) {A C : Finset (Pt d)}
    (hC : (C : Set (Pt d)) ⊆ frontier K) (hAC : A ⊆ C) :
    minLights K (A : Set (Pt d)) ≤ minLights K (C : Set (Pt d)) := by
  rw [minLights_eq_nt, minLights_eq_nt]
  have hKn := isConvexBody_iff_nt.mp hK
  exact HadwigerNoTriple.minLights_mono (dim_ge_one hd) hKn
    (hC.trans hKn.frontier_subset) (fun _ hx => hAC hx)

private lemma attain_lights (hd : 1 ≤ d) {K : Set (Pt d)}
    (hK : IsConvexBody K) {C : Finset (Pt d)}
    (hC : (C : Set (Pt d)) ⊆ frontier K) :
    ∃ U : Finset (Pt d), U.card = minLights K (C : Set (Pt d)) ∧
      IlluminatesSet K U (C : Set (Pt d)) := by
  have hKn := isConvexBody_iff_nt.mp hK
  obtain ⟨U, hc, hu⟩ := HadwigerNoTriple.exists_minLights_attained
    (dim_ge_one hd) hKn (hC.trans hKn.frontier_subset)
  exact ⟨U, by rw [minLights_eq_nt]; exact hc, illuminatesSet_iff_nt.mpr hu⟩

private lemma light_of_cover {K : Set (Pt d)} {C : Finset (Pt d)}
    {U : Finset (Pt d)} (h : IlluminatesSet K U (C : Set (Pt d))) :
    minLights K (C : Set (Pt d)) ≤ U.card := by
  rw [minLights_eq_nt]
  exact HadwigerNoTriple.minLights_le_of_illuminatesSet (illuminatesSet_iff_nt.mp h)

private lemma light_sub {K : Set (Pt d)} {x t : Pt d}
    (hx : x ∈ frontier K) (ht : t ∈ interior K) :
    Illuminates K (t - x) x := by
  have hne : x ≠ t := by
    intro he
    subst t
    exact hx.2 ht
  exact illuminates_iff_nt.mpr
    (HadwigerNoTriple.illuminates_sub_of_mem_interior hne ht)

private lemma light_insert_le (hd : 1 ≤ d) {K : Set (Pt d)}
    (hK : IsConvexBody K) {C : Finset (Pt d)} {q : Pt d}
    (hC : (C : Set (Pt d)) ⊆ frontier K) (hq : q ∈ frontier K) :
    minLights K ((insert q C : Finset (Pt d)) : Set (Pt d)) ≤
      minLights K (C : Set (Pt d)) + 1 := by
  obtain ⟨U, hc, hu⟩ := attain_lights hd hK hC
  obtain ⟨t, ht⟩ := hK.2.2
  have hcov : IlluminatesSet K (insert (t - q) U)
      ((insert q C : Finset (Pt d)) : Set (Pt d)) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with he | hx
    · subst x
      exact ⟨t - q, Finset.mem_insert_self _ _, light_sub hq ht⟩
    · obtain ⟨u, huU, hul⟩ := hu x hx
      exact ⟨u, Finset.mem_insert_of_mem huU, hul⟩
  calc
    _ ≤ (insert (t - q) U).card := light_of_cover hcov
    _ ≤ U.card + 1 := Finset.card_insert_le _ _
    _ = _ := by rw [hc]

private lemma env_exposure_subset (hd : 1 ≤ d) {K : Set (Pt d)}
    (hK : IsConvexBody K) {Z T : Finset (Pt d)}
    (hZ : (Z : Set (Pt d)) ⊆ frontier K)
    (μ : Measure (Pt d)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1)
    (hs : StrictnessHypotheses K Z μ) (hTZ : T ⊆ Z)
    {x : Pt d} (hx : x ∈ Z) (hxT : x ∉ T) :
    translateEnvelope μ (T : Set (Pt d)) < translateEnvelope μ (Z : Set (Pt d)) := by
  have hsub : T ⊆ Z.erase x := by
    intro y hy
    exact Finset.mem_erase.mpr ⟨fun he => hxT (he ▸ hy), hTZ hy⟩
  exact lt_of_le_of_lt (env_mono μ hsub)
    (lemma_finite_exposure hd hK hZ hx (convpos_out hs.1 hx) μ hμ hs.2.2)

private lemma equal_case (hd : 1 ≤ d) {K : Set (Pt d)}
    (hK : IsConvexBody K) {C : Finset (Pt d)} {q : Pt d}
    (hC : (C : Set (Pt d)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqC : q ∉ C)
    (hTF : IsTriangleFree (compatGraph K C))
    (μ : Measure (Pt d)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1)
    (heq : minLights K ((insert q C : Finset (Pt d)) : Set (Pt d)) =
      minLights K (C : Set (Pt d))) :
    (minLights K ((insert q C : Finset (Pt d)) : Set (Pt d)) : ℝ) ≤
      translateEnvelope μ ((insert q C : Finset (Pt d)) : Set (Pt d)) ∧
    (StrictnessHypotheses K (insert q C) μ →
      (minLights K ((insert q C : Finset (Pt d)) : Set (Pt d)) : ℝ) <
        translateEnvelope μ ((insert q C : Finset (Pt d)) : Set (Pt d))) := by
  have hc := (corollary_1_3_proof hd hK hC hTF μ hμ).1
  have hsub : C ⊆ insert q C := Finset.subset_insert _ _
  rw [heq]
  exact ⟨hc.trans (env_mono μ hsub), fun hs =>
    lt_of_le_of_lt hc (env_exposure_subset hd hK (front_insert hC hq)
      μ hμ hs hsub (Finset.mem_insert_self _ _) hqC)⟩

section Matching

variable {V W : Type*} [Fintype V] [Fintype W]

private noncomputable def covered (M : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter (matchingSaturates M)

private lemma mem_covered {M : Finset (Sym2 V)} {x : V} :
    x ∈ covered M ↔ matchingSaturates M x := by
  simp [covered]

private lemma matching_card {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsGraphMatching G M) :
    (covered M).card = 2 * M.card := by
  let ends : Sym2 V → Finset V := fun e => Finset.univ.filter (fun v => v ∈ e)
  have he : ∀ e ∈ M, (ends e).card = 2 := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hadj : G.Adj x y := hM.1 _ he
      have hne : x ≠ y := hadj.ne
      have hends : ends s(x, y) = {x, y} := by
        ext v
        simp [ends, Sym2.mem_iff]
      rw [hends, Finset.card_pair hne]
  have hd : Set.PairwiseDisjoint (M : Set (Sym2 V)) ends := by
    intro e he f hf hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hM.2 e he f hf hne x (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hy).2
  have hcov : covered M = M.biUnion ends := by
    ext x
    simp [covered, matchingSaturates, ends]
  rw [hcov, Finset.card_biUnion hd]
  calc
    _ = ∑ _e ∈ M, 2 := Finset.sum_congr rfl he
    _ = 2 * M.card := by simp [Nat.mul_comm]

private lemma perfect_card {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsPerfectGraphMatching G M) :
    Fintype.card V = 2 * M.card := by
  have hcov : covered M = Finset.univ := by
    ext x
    simp [mem_covered, hM.2 x]
  simpa [hcov] using matching_card hM.1

private lemma maximum_bound (G : SimpleGraph V) :
    2 * maxMatchingSize G ≤ Fintype.card V := by
  obtain ⟨M, hM, hm⟩ := exists_isMaximumMatching G
  have hle := Finset.card_le_univ (covered M)
  rw [matching_card hM.1, hm] at hle
  exact hle

private lemma maximum_card_eq {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsMaximumMatching G M) :
    M.card = maxMatchingSize G := by
  obtain ⟨N, hN, hc⟩ := exists_isMaximumMatching G
  rw [← hc]
  exact le_antisymm (hN.2 M hM.1) (hM.2 N hN.1)

private lemma perfect_maximum {G : SimpleGraph V} (hp : HasPerfectMatching G) :
    2 * maxMatchingSize G = Fintype.card V := by
  obtain ⟨M, hm⟩ := hp
  obtain ⟨N, hn, hc⟩ := exists_isMaximumMatching G
  have hle := hn.2 M hm.1
  have he := perfect_card hm
  have hb := maximum_bound G
  omega

private lemma no_perfect_bound {G : SimpleGraph V}
    (hp : ¬ HasPerfectMatching G) :
    2 * maxMatchingSize G < Fintype.card V := by
  obtain ⟨M, hM, hc⟩ := exists_isMaximumMatching G
  have hne : covered M ≠ Finset.univ := by
    intro he
    apply hp
    refine ⟨M, hM.1, ?_⟩
    intro x
    apply mem_covered.mp
    rw [he]
    exact Finset.mem_univ _
  have hlt := Finset.card_lt_card
    (show covered M ⊂ Finset.univ from
      ⟨Finset.subset_univ _, fun h => hne (Finset.Subset.antisymm
        (Finset.subset_univ _) h)⟩)
  rw [matching_card hM.1, hc, Finset.card_univ] at hlt
  exact hlt

private lemma matching_subset {G : SimpleGraph V} {M N : Finset (Sym2 V)}
    (hM : IsGraphMatching G M) (h : N ⊆ M) : IsGraphMatching G N := by
  exact ⟨fun e he => hM.1 e (h he),
    fun e he f hf => hM.2 e (h he) f (h hf)⟩

private lemma pm_transport {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : Function.Bijective f)
    (hadj : ∀ x y, G.Adj x y → H.Adj (f x) (f y))
    (hp : HasPerfectMatching G) : HasPerfectMatching H := by
  obtain ⟨M, hm, hs⟩ := hp
  let g : Sym2 V → Sym2 W := Sym2.map f
  have hmem : ∀ (e : Sym2 V) (x : V), f x ∈ g e ↔ x ∈ e := by
    intro e x
    induction e using Sym2.inductionOn with
    | _ a b =>
      change f x ∈ s(f a, f b) ↔ x ∈ s(a, b)
      simp [Sym2.mem_iff, hf.1.eq_iff]
  refine ⟨M.image g, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    induction a using Sym2.inductionOn with
    | _ x y =>
      exact hadj x y (hm.1 _ ha)
  · intro e he e' he' hne v hv hv'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨x, rfl⟩ := hf.2 v
    exact hm.2 a ha b hb (fun h => hne (congrArg g h)) x
      ((hmem a x).mp hv) ((hmem b x).mp hv')
  · intro v
    obtain ⟨x, rfl⟩ := hf.2 v
    obtain ⟨e, he, hx⟩ := hs x
    exact ⟨g e, Finset.mem_image_of_mem g he, (hmem e x).mpr hx⟩

end Matching

private lemma matching_cover {K : Set (Pt d)} (hK : IsConvexBody K)
    {C Z : Finset (Pt d)} (hC : (C : Set (Pt d)) ⊆ frontier K)
    {M : Finset (Sym2 C)} (hM : IsGraphMatching (compatGraph K C) M)
    (S : Finset C) (U : Finset (Pt d))
    (hcov : ∀ z ∈ Z, (∃ u ∈ U, Illuminates K u z) ∨
      ∃ x : C, z = x.1 ∧ (x ∈ S ∨ matchingSaturates M x)) :
    minLights K (Z : Set (Pt d)) ≤ U.card + S.card + M.card := by
  obtain ⟨t, ht⟩ := hK.2.2
  have hedge : ∀ e : ↥M, ∃ u : Pt d, ∀ x : C, x ∈ e.1 → Illuminates K u x.1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hc : AreCompatible K a.1 b.1 := hM.1 _ he
      obtain ⟨u, ha, hb⟩ := hc.2
      refine ⟨u, ?_⟩
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact ha
      · exact hb
  choose g hg using hedge
  let D := S.image (fun x : C => t - x.1)
  let L := M.attach.image g
  have hlight : IlluminatesSet K (U ∪ D ∪ L) (Z : Set (Pt d)) := by
    intro z hz
    rcases hcov z hz with ⟨u, hu, hl⟩ | ⟨x, rfl, hx | hx⟩
    · exact ⟨u, Finset.mem_union_left _ (Finset.mem_union_left _ hu), hl⟩
    · exact ⟨t - x.1, Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hx)), light_sub (hC x.2) ht⟩
    · obtain ⟨e, he, hxe⟩ := hx
      exact ⟨g ⟨e, he⟩, Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_attach M ⟨e, he⟩)),
        hg ⟨e, he⟩ x hxe⟩
  have hD : D.card ≤ S.card := Finset.card_image_le
  have hL : L.card ≤ M.card := by
    simpa [L] using (Finset.card_image_le (s := M.attach) (f := g))
  have h₁ := Finset.card_union_le U D
  have h₂ := Finset.card_union_le (U ∪ D) L
  exact (light_of_cover hlight).trans (by omega)

private lemma exposable_equal (hd : 1 ≤ d) {K : Set (Pt d)}
    (hK : IsConvexBody K) {C : Finset (Pt d)} {q : Pt d}
    (hC : (C : Set (Pt d)) ⊆ frontier K) (hq : q ∈ frontier K)
    (hTF : IsTriangleFree (compatGraph K C))
    (h : ∃ v ∈ geExposableFinset K C, AreCompatible K q v) :
    minLights K ((insert q C : Finset (Pt d)) : Set (Pt d)) =
      minLights K (C : Set (Pt d)) := by
  obtain ⟨v, hv, _, u, huq, huv⟩ := h
  obtain ⟨hvC, hv', M, hM, hunsat⟩ := mem_geE.mp hv
  let x : C := ⟨v, hvC⟩
  let T : Finset C := Finset.univ \ covered M
  have hxT : x ∈ T := by
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hunsat (mem_covered.mp h)⟩
  have hcard : T.card = C.card - 2 * M.card := by
    rw [show T = Finset.univ \ covered M from rfl,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      matching_card hM.1, Finset.card_univ, Fintype.card_coe]
  have hcost := matching_cover (Z := insert q C) hK hC hM.1 (T.erase x) {u}
    (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Or.inl ⟨u, Finset.mem_singleton_self _, huq⟩
      · by_cases he : z = v
        · subst z
          exact Or.inl ⟨u, Finset.mem_singleton_self _, huv⟩
        · let y : C := ⟨z, hz⟩
          refine Or.inr ⟨y, rfl, ?_⟩
          by_cases hy : matchingSaturates M y
          · exact Or.inr hy
          · exact Or.inl (Finset.mem_erase.mpr
              ⟨fun hxy => he (congrArg Subtype.val hxy),
               Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hy (mem_covered.mp h)⟩⟩))
  have hm := maximum_card_eq hM
  have hp := Finset.card_pos.mpr ⟨x, hxT⟩
  rw [Finset.card_singleton, Finset.card_erase_of_mem hxT] at hcost
  apply le_antisymm
  · rw [minLights_eq_card_sub_maxMatchingSize hd hK hC hTF]
    omega
  · exact light_mono hd hK (front_insert hC hq) (Finset.subset_insert _ _)

private lemma remainder_perfect {K : Set (Pt d)} (C : Finset (Pt d)) :
    HasPerfectMatching (compatGraph K (geRemainderFinset K C)) := by
  let G := compatGraph K C
  let R := geRemainderFinset K C
  let f : ↥(geRemainder G) → ↥R := fun x =>
    ⟨x.1.1, mem_geR.mpr ⟨x.1.2, x.1.2, x.2⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have he := congrArg (fun z : ↥R => z.1) h
      exact Subtype.ext (Subtype.ext he)
    · rintro ⟨r, hr⟩
      obtain ⟨hrC, hr', hrem⟩ := mem_geR.mp hr
      exact ⟨⟨⟨r, hr'⟩, hrem⟩, rfl⟩
  have hp := (gallai_edmonds_structure G).2.2.2.2.1
  exact pm_transport f hf (fun _ _ h => h) hp

private lemma remainder_even {K : Set (Pt d)} {R : Finset (Pt d)}
    (hp : HasPerfectMatching (compatGraph K R)) : Even R.card := by
  obtain ⟨M, hM⟩ := hp
  have he := perfect_card hM
  rw [Fintype.card_coe] at he
  exact ⟨M.card, by omega⟩

private lemma perfect_lights (hd : 1 ≤ d) {K : Set (Pt d)}
    (hK : IsConvexBody K) {R : Finset (Pt d)}
    (hR : (R : Set (Pt d)) ⊆ frontier K)
    (hTF : IsTriangleFree (compatGraph K R))
    (hp : HasPerfectMatching (compatGraph K R)) :
    minLights K (R : Set (Pt d)) = R.card / 2 := by
  have hm := perfect_maximum hp
  rw [Fintype.card_coe] at hm
  rw [minLights_eq_card_sub_maxMatchingSize hd hK hR hTF]
  omega

private lemma remainder_light_increment (hd : 1 ≤ d) {K : Set (Pt d)}
    (hK : IsConvexBody K) {C : Finset (Pt d)} {q : Pt d}
    (hC : (C : Set (Pt d)) ⊆ frontier K)
    (hq : q ∈ frontier K)
    (hTF : IsTriangleFree (compatGraph K C))
    (hmNe : minLights K ((insert q C : Finset (Pt d)) : Set (Pt d)) ≠
      minLights K (C : Set (Pt d))) :
    let R := geRemainderFinset K C
    minLights K ((insert q R : Finset (Pt d)) : Set (Pt d)) = R.card / 2 + 1 := by
  let R := geRemainderFinset K C
  let G := compatGraph K C
  have hRC : R ⊆ C := fun _ hx => (mem_geR.mp hx).1
  have hR := front_subset hC hRC
  have hp : HasPerfectMatching (compatGraph K R) := remainder_perfect C
  have hml := perfect_lights hd hK hR (tf_subset hTF hRC) hp
  have hupper := light_insert_le hd hK hR hq
  have hlower := light_mono hd hK (front_insert hC hq) (Finset.subset_insert q C)
  obtain ⟨M, hM, hcM⟩ := exists_isMaximumMatching G
  let N := M.filter (fun e => ∀ x : C, x ∈ e → x.1 ∉ R)
  let P := M \ N
  let S := Finset.univ \ covered M
  have hNM : N ⊆ M := Finset.filter_subset _ _
  have hPM : P ⊆ M := Finset.sdiff_subset
  have hN := matching_subset hM.1 hNM
  have hP := matching_subset hM.1 hPM
  have hpart : P.card = M.card - N.card := Finset.card_sdiff_of_subset hNM
  have hS : S.card = C.card - 2 * M.card := by
    rw [show S = Finset.univ \ covered M from rfl,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      matching_card hM.1, Finset.card_univ, Fintype.card_coe]
  have hGE := maximum_matching_gallai_edmonds G hM
  have hsat : ∀ x : C, x.1 ∈ R → matchingSaturates P x := by
    intro x hx
    obtain ⟨_, hx', hr⟩ := mem_geR.mp hx
    have hr' : x ∈ geRemainder G := hr
    obtain ⟨y, hy, he⟩ := hGE.2.1 x hr'
    refine ⟨s(x, y), Finset.mem_sdiff.mpr ⟨he, ?_⟩, by simp⟩
    intro hn
    exact (Finset.mem_filter.mp hn).2 x (by simp) hx
  have hRcard : R.card ≤ 2 * P.card := by
    have hsub : R ⊆ (covered P).image (fun x : C => x.1) := by
      intro r hr
      let x : C := ⟨r, hRC hr⟩
      exact Finset.mem_image.mpr ⟨x, mem_covered.mpr (hsat x hr), rfl⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (matching_card hP).le)
  obtain ⟨U, hcU, hu⟩ := attain_lights hd hK (front_insert hR hq)
  have hcost := matching_cover (Z := insert q C) hK hC hN S U
    (by
      intro z hz
      by_cases hzR : z ∈ insert q R
      · exact Or.inl (hu z hzR)
      have hzC : z ∈ C := (Finset.mem_insert.mp hz).resolve_left
        (fun h => hzR (Finset.mem_insert.mpr (Or.inl h)))
      let x : C := ⟨z, hzC⟩
      have hxr : x.1 ∉ R := fun h => hzR (Finset.mem_insert_of_mem h)
      refine Or.inr ⟨x, rfl, ?_⟩
      by_cases hx : matchingSaturates M x
      · right
        obtain ⟨e, he, hxe⟩ := hx
        refine ⟨e, Finset.mem_filter.mpr ⟨he, ?_⟩, hxe⟩
        intro y hy hyr
        obtain ⟨_, hy', hry⟩ := mem_geR.mp hyr
        have hry' : y ∈ geRemainder G := hry
        obtain ⟨w, hw, hew⟩ := hGE.2.1 y hry'
        have heq : e = s(y, w) := by
          by_contra hne
          exact hM.1.2 e he _ hew hne y hy (by simp)
        rw [heq] at hxe
        rcases Sym2.mem_iff.mp hxe with hxy | hxw
        · exact hxr (hxy.symm ▸ hyr)
        · have hwR : w.1 ∈ R := mem_geR.mpr ⟨w.2, w.2, hw⟩
          exact hxr (hxw.symm ▸ hwR)
      · exact Or.inl (Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun h => hx (mem_covered.mp h)⟩))
  have hmC := minLights_eq_card_sub_maxMatchingSize hd hK hC hTF
  have hbound := maximum_bound G
  rw [Fintype.card_coe] at hbound
  have hnle := Finset.card_le_card hNM
  change minLights K ((insert q R : Finset (Pt d)) : Set (Pt d)) = R.card / 2 + 1
  change M.card = maxMatchingSize (compatGraph K C) at hcM
  change 2 * maxMatchingSize (compatGraph K C) ≤ C.card at hbound
  omega

section OddComponents

private lemma mod_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, f i) % 2 ≤ ∑ i ∈ s, f i % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    omega

private lemma set_card_fin {α : Type*} (s : Set α) [Fintype s] :
    s.ncard = Fintype.card s := by
  let T := Finset.univ.image (fun x : s => x.1)
  have ht : (T : Set α) = s := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.2
    · intro hx
      exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩
  calc
    s.ncard = (T : Set α).ncard := by rw [ht]
    _ = T.card := by simp
    _ = Fintype.card s := by
      unfold T
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]

private lemma set_card_filter {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    {x : α | p x}.ncard = (Finset.univ.filter p).card := by
  let T := Finset.univ.filter p
  have ht : {x : α | p x} = (T : Set α) := by
    ext x
    simp [T]
  rw [ht]
  change (T : Set α).ncard = T.card
  simp

private lemma odd_count_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    oddComponentsCount G =
      ∑ c : G.ConnectedComponent,
        (∑ x : V, if G.connectedComponentMk x = c then 1 else 0) % 2 := by
  have hn : ∀ c : G.ConnectedComponent,
      c.supp.ncard = ∑ x : V, if G.connectedComponentMk x = c then 1 else 0 := by
    intro c
    change {x : V | G.connectedComponentMk x = c}.ncard = _
    rw [set_card_filter]
    simp [← Finset.sum_filter]
  unfold oddComponentsCount
  rw [set_card_filter]
  calc
    _ = ∑ c : G.ConnectedComponent, if Odd c.supp.ncard then 1 else 0 := by
      simp [← Finset.sum_filter]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      rw [← hn c]
      by_cases h : Odd c.supp.ncard
      · rw [if_pos h]
        exact (Nat.odd_iff.mp h).symm
      · rw [if_neg h]
        have hne : c.supp.ncard % 2 ≠ 1 := mt Nat.odd_iff.mpr h
        omega

private lemma odd_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    oddComponentsCount G ≤ Fintype.card V := by
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [odd_count_sum]
  calc
    _ ≤ ∑ c : G.ConnectedComponent,
        ∑ x : V, if G.connectedComponentMk x = c then 1 else 0 := by
      exact Finset.sum_le_sum (fun _ _ => Nat.mod_le _ _)
    _ = _ := by
      rw [Finset.sum_comm]
      simp

private lemma coarsen_parity {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]
    (a : V → I) (b : I → J) :
    (∑ j : J, (∑ x : V, if b (a x) = j then 1 else 0) % 2) ≤
      ∑ i : I, (∑ x : V, if a x = i then 1 else 0) % 2 := by
  let n := fun i : I => ∑ x : V, if a x = i then 1 else 0
  have he : ∀ j : J, (∑ x : V, if b (a x) = j then 1 else 0) =
      ∑ i : I, (if b i = j then 1 else 0) * n i := by
    intro j
    dsimp [n]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset I))]
    simp [mul_ite]
  calc
    _ ≤ ∑ j : J, ∑ i : I, ((if b i = j then 1 else 0) * n i) % 2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [he j]
      exact mod_sum_le _ _
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      change (∑ j : J, ((if b i = j then 1 else 0) * n i) % 2) = n i % 2
      simp [ite_mul, apply_ite (fun k : ℕ => k % 2)]

private lemma odd_embedding {V W : Type*} [Fintype V] [Fintype W]
    (F : SimpleGraph V) (G : SimpleGraph W)
    (f : V → W) (hf : Function.Injective f)
    (ha : ∀ x y, F.Adj x y → G.Adj (f x) (f y))
    (n : ℕ) (hn : Fintype.card W = Fintype.card V + n)
    (hn2 : n ≤ 2)
    (hp : n = 2 → ∀ x y : W, x ∉ Set.range f → y ∉ Set.range f →
      x ≠ y → G.Adj x y) :
    oddComponentsCount G ≤ oddComponentsCount F + n % 2 := by
  letI : Fintype F.ConnectedComponent := Fintype.ofFinite _
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let φ : F →g G := ⟨f, fun {_ _} h => ha _ _ h⟩
  let b : F.ConnectedComponent → G.ConnectedComponent :=
    Quot.lift (r := F.Reachable) (fun x => G.connectedComponentMk (f x)) (by
      intro x y h
      exact Quot.sound (r := G.Reachable) (h.map φ))
  let D := Finset.univ \ Finset.univ.image f
  have hD : ∀ y : W, y ∈ D ↔ y ∉ Set.range f := by
    intro y
    simp [D, Set.mem_range]
  have hcD : D.card = n := by
    dsimp [D]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_image_of_injective _ hf, Finset.card_univ, Finset.card_univ]
    omega
  let w := fun (c : G.ConnectedComponent) (x : W) =>
    if G.connectedComponentMk x = c then 1 else 0
  have hsplit : ∀ c : G.ConnectedComponent, (∑ x : W, w c x) =
      (∑ x : V, w c (f x)) + ∑ y ∈ D, w c y := by
    intro c
    have hsum := Finset.sum_sdiff (s₁ := Finset.univ.image f)
      (s₂ := Finset.univ) (f := w c) (Finset.subset_univ _)
    rw [Finset.sum_image hf.injOn] at hsum
    dsimp [D]
    omega
  have hrem : (∑ c : G.ConnectedComponent, (∑ y ∈ D, w c y) % 2) ≤ n % 2 := by
    by_cases htwo : n = 2
    · obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.mp (hcD.trans htwo)
      have hx : x ∉ Set.range f := (hD x).mp (by rw [he]; simp)
      have hy : y ∉ Set.range f := (hD y).mp (by rw [he]; simp)
      have hadj := hp htwo x y hx hy hxy
      have hcc : G.connectedComponentMk x = G.connectedComponentMk y :=
        Quot.sound (r := G.Reachable) hadj.reachable
      have hz : ∀ c : G.ConnectedComponent, (∑ y ∈ D, w c y) % 2 = 0 := by
        intro c
        rw [he, Finset.sum_insert (by simpa using hxy), Finset.sum_singleton]
        dsimp [w]
        rw [hcc]
        split <;> norm_num
      simp [hz]
    · calc
        _ ≤ ∑ c : G.ConnectedComponent, ∑ y ∈ D, w c y :=
          Finset.sum_le_sum (fun _ _ => Nat.mod_le _ _)
        _ = D.card := by
          rw [Finset.sum_comm]
          simp [w]
        _ ≤ n % 2 := by omega
  have hmain : (∑ c : G.ConnectedComponent, (∑ x : V, w c (f x)) % 2) ≤
      oddComponentsCount F := by
    rw [odd_count_sum]
    exact coarsen_parity F.connectedComponentMk b
  rw [odd_count_sum G]
  change (∑ c : G.ConnectedComponent, (∑ x : W, w c x) % 2) ≤ _
  calc
    _ ≤ ∑ c : G.ConnectedComponent,
        ((∑ x : V, w c (f x)) % 2 + (∑ y ∈ D, w c y) % 2) := by
      apply Finset.sum_le_sum
      intro c _
      rw [hsplit]
      omega
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add hmain hrem

private lemma odd_bijective {V W : Type*} [Fintype V] [Fintype W]
    (F : SimpleGraph V) (G : SimpleGraph W)
    (f : V → W) (hf : Function.Bijective f)
    (ha : ∀ x y, F.Adj x y → G.Adj (f x) (f y)) :
    oddComponentsCount G ≤ oddComponentsCount F := by
  have hc := Fintype.card_congr (Equiv.ofBijective f hf)
  simpa using odd_embedding F G f hf.1 ha 0 (by omega) (by omega)
    (by intro h; omega)

end OddComponents

private lemma ge_size_bound (hd : 1 ≤ d) {K : Set (Pt d)}
    (hK : IsConvexBody K) {C : Finset (Pt d)}
    (hC : (C : Set (Pt d)) ⊆ frontier K)
    (hTF : IsTriangleFree (compatGraph K C)) :
    minLights K (C : Set (Pt d)) ≤
      minLights K ((geExposableFinset K C : Finset (Pt d)) : Set (Pt d)) +
        (geRemainderFinset K C).card / 2 := by
  let G := compatGraph K C
  let E := geExposableFinset K C
  let A := geNeighborsFinset K C
  let R := geRemainderFinset K C
  have hEC : E ⊆ C := fun _ hx => (mem_geE.mp hx).1
  have hAC : A ⊆ C := fun _ hx => (mem_geA.mp hx).1
  have hRC : R ⊆ C := fun _ hx => (mem_geR.mp hx).1
  have hGE := gallai_edmonds_structure G
  have hpart : C = E ∪ A ∪ R := by
    ext x
    constructor
    · intro hx
      rcases hGE.1 ⟨x, hx⟩ with he | ha | hr
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_geE.mpr ⟨hx, hx, he⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_geA.mpr ⟨hx, hx, ha⟩))
      · exact Finset.mem_union_right _ (mem_geR.mpr ⟨hx, hx, hr⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact hEC h
        · exact hAC h
      · exact hRC h
  have hdEA : Disjoint E A := by
    apply Finset.disjoint_left.mpr
    intro x he ha
    obtain ⟨_, hx, he'⟩ := mem_geE.mp he
    obtain ⟨_, _, ha'⟩ := mem_geA.mp ha
    exact ha'.1 he'
  have hdR : Disjoint (E ∪ A) R := by
    apply Finset.disjoint_left.mpr
    intro x hx hr
    obtain ⟨_, _, hr'⟩ := mem_geR.mp hr
    rcases Finset.mem_union.mp hx with he | ha
    · obtain ⟨_, _, he'⟩ := mem_geE.mp he
      exact hr'.1 he'
    · obtain ⟨_, _, ha'⟩ := mem_geA.mp ha
      exact hr'.2 ha'
  have hcard : C.card = E.card + A.card + R.card := by
    calc
      C.card = (E ∪ A ∪ R).card := congrArg Finset.card hpart
      _ = _ := by rw [Finset.card_union_of_disjoint hdR, Finset.card_union_of_disjoint hdEA]
  let fa : ↥A → ↥(geNeighbors G) := fun x =>
    ⟨⟨x.1, hAC x.2⟩, by
      obtain ⟨_, _, h⟩ := mem_geA.mp x.2
      exact h⟩
  have hfa : Function.Bijective fa := by
    constructor
    · intro x y h
      exact Subtype.ext (congrArg (fun z : ↥(geNeighbors G) => z.1.1) h)
    · rintro ⟨⟨x, hx⟩, h⟩
      exact ⟨⟨x, mem_geA.mpr ⟨hx, hx, h⟩⟩, rfl⟩
  have hAcard : (geNeighbors G).ncard = A.card := by
    rw [set_card_fin, ← Fintype.card_coe A]
    exact (Fintype.card_congr (Equiv.ofBijective fa hfa)).symm
  let H := compatGraph K E
  let D := {x : ↥E | x ∉ (∅ : Finset E)}
  let f : ↥D → ↥(geExposable G) := fun x =>
    ⟨⟨x.1.1, hEC x.1.2⟩, by
      obtain ⟨_, _, h⟩ := mem_geE.mp x.1.2
      exact h⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (Subtype.ext (congrArg
        (fun z : ↥(geExposable G) => z.1.1) h))
    · rintro ⟨⟨x, hx⟩, he⟩
      exact ⟨⟨⟨x, mem_geE.mpr ⟨hx, hx, he⟩⟩, by simp [D]⟩, rfl⟩
  have ho := odd_bijective (H.induce D) (G.induce (geExposable G)) f hf
    (fun _ _ h => h)
  have ht := (tutte_berge H).1 ∅
  rw [Fintype.card_coe, Finset.card_empty] at ht
  have hge := hGE.2.2.2.2.2.2
  rw [Fintype.card_coe, hAcard] at hge
  have hmC := minLights_eq_card_sub_maxMatchingSize hd hK hC hTF
  have hmE := minLights_eq_card_sub_maxMatchingSize hd hK (front_subset hC hEC)
    (tf_subset hTF hEC)
  have hbe := maximum_bound H
  have hbc := maximum_bound G
  rw [Fintype.card_coe] at hbe hbc
  change minLights K (C : Set (Pt d)) = C.card - maxMatchingSize G at hmC
  change minLights K (E : Set (Pt d)) = E.card - maxMatchingSize H at hmE
  change 2 * maxMatchingSize H + oddComponentsCount (H.induce D) ≤ E.card + 0 at ht
  change minLights K (C : Set (Pt d)) ≤ minLights K (E : Set (Pt d)) + R.card / 2
  omega

private noncomputable def envelopeMass (μ : Measure (Pt d)) (Y : Finset (Pt d)) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ ν : Measure (Pt d),
    (∀ x ∈ Y, translateMeasure μ x ≤ ν) ∧ ν Set.univ = r}

private lemma envelopeMass_finite (μ : Measure (Pt d)) [IsProbabilityMeasure μ]
    (Y : Finset (Pt d)) : envelopeMass μ Y ≠ ⊤ := by
  have hex : ∃ ν : Measure (Pt d), (∀ x ∈ Y, translateMeasure μ x ≤ ν) ∧
      ν Set.univ ≠ ⊤ := by
    induction Y using Finset.induction_on with
    | empty =>
      exact ⟨0, by simp, by simp⟩
    | @insert a Y ha ih =>
      obtain ⟨ν, hν, hfin⟩ := ih
      refine ⟨translateMeasure μ a + ν, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact le_add_of_nonneg_right (show 0 ≤ ν from bot_le)
        · exact (hν x hx).trans
            (le_add_of_nonneg_left (show 0 ≤ translateMeasure μ a from bot_le))
      · rw [Measure.add_apply]
        apply ENNReal.add_ne_top.mpr
        refine ⟨?_, hfin⟩
        unfold translateMeasure
        rw [Measure.map_apply
          (show Measurable (fun t : Pt d => t + a) from measurable_id.add measurable_const)
          MeasurableSet.univ]
        simp
  obtain ⟨ν, hν, hfin⟩ := hex
  unfold envelopeMass
  apply ne_of_lt
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hfin)
  exact sInf_le ⟨ν, hν, rfl⟩

private lemma envelope_split {K : Set (Pt d)} (hK : IsConvexBody K)
    {A B : Finset (Pt d)}
    (hA : (A : Set (Pt d)) ⊆ frontier K)
    (hB : (B : Set (Pt d)) ⊆ frontier K)
    (hd : Disjoint A B)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ AreCompatible K a b)
    (μ : Measure (Pt d)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1) :
    translateEnvelope μ (A : Set (Pt d)) + translateEnvelope μ (B : Set (Pt d)) ≤
      translateEnvelope μ ((A ∪ B : Finset (Pt d)) : Set (Pt d)) := by
  let S : Set (Pt d) := ⋃ a ∈ A, (fun t : Pt d => t - a) ⁻¹' interior K
  have hS : MeasurableSet S := by
    apply IsOpen.measurableSet
    exact isOpen_iUnion (fun a => isOpen_iUnion (fun _ =>
      isOpen_interior.preimage (continuous_id.sub continuous_const)))
  have hSA : ∀ a ∈ A, ∀ t ∈ interior K, t + a ∈ S := by
    intro a ha t ht
    apply Set.mem_iUnion.mpr
    refine ⟨a, Set.mem_iUnion.mpr ⟨ha, ?_⟩⟩
    simpa using ht
  have hSB : ∀ b ∈ B, ∀ t ∈ interior K, t + b ∈ Sᶜ := by
    intro b hb t ht hs
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hs
    obtain ⟨haA, hta⟩ := Set.mem_iUnion.mp ha
    have hne : a ≠ b := by
      intro he
      exact Finset.disjoint_left.mp hd haA (he.symm ▸ hb)
    apply hno a haA b hb
    apply (areCompatible_iff_inter_interior_nonempty hK (hA haA) (hB hb) hne).mpr
    refine ⟨t + b, ?_, ?_⟩
    · exact ⟨t + b - a, hta, a, rfl, sub_add_cancel _ _⟩
    · exact ⟨t, ht, b, rfl, rfl⟩
  have hae : ∀ᵐ t ∂μ, t ∈ interior K := by
    rw [ae_iff]
    change μ (interior K)ᶜ = 0
    rw [measure_compl isOpen_interior.measurableSet (measure_ne_top _ _), hμ]
    simp
  have hrestrict : ∀ (T : Set (Pt d)), MeasurableSet T →
      ∀ x : Pt d, (∀ t ∈ interior K, t + x ∈ T) →
      ∀ ν : Measure (Pt d), translateMeasure μ x ≤ ν →
        translateMeasure μ x ≤ ν.restrict T := by
    intro T hT x hx ν hν
    have hmem : ∀ᵐ y ∂translateMeasure μ x, y ∈ T := by
      rw [ae_iff]
      change translateMeasure μ x Tᶜ = 0
      unfold translateMeasure
      rw [Measure.map_apply
        (show Measurable (fun t : Pt d => t + x) from measurable_id.add measurable_const)
        hT.compl]
      change μ {t : Pt d | ¬ t + x ∈ T} = 0
      rw [← ae_iff]
      filter_upwards [hae] with t ht
      exact hx t ht
    calc
      translateMeasure μ x = (translateMeasure μ x).restrict T :=
        (Measure.restrict_eq_self_of_ae_mem hmem).symm
      _ ≤ ν.restrict T := Measure.restrict_mono (Set.Subset.rfl) hν
  have hmass : envelopeMass μ A + envelopeMass μ B ≤ envelopeMass μ (A ∪ B) := by
    unfold envelopeMass
    apply le_sInf
    rintro r ⟨ν, hν, rfl⟩
    have ha : envelopeMass μ A ≤ ν S := by
      apply sInf_le
      refine ⟨ν.restrict S, ?_, by simp⟩
      intro x hx
      exact hrestrict S hS x (hSA x hx) ν (hν x (Finset.mem_union_left _ hx))
    have hb : envelopeMass μ B ≤ ν Sᶜ := by
      apply sInf_le
      refine ⟨ν.restrict Sᶜ, ?_, by simp⟩
      intro x hx
      exact hrestrict Sᶜ hS.compl x (hSB x hx) ν (hν x (Finset.mem_union_right _ hx))
    exact (add_le_add ha hb).trans (measure_add_measure_compl (μ := ν) hS).le
  change (envelopeMass μ A).toReal + (envelopeMass μ B).toReal ≤
    (envelopeMass μ (A ∪ B)).toReal
  rw [← ENNReal.toReal_add (envelopeMass_finite μ A) (envelopeMass_finite μ B)]
  exact ENNReal.toReal_mono (envelopeMass_finite μ _) hmass

theorem decomp_step2_reduce_to_R (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqC : q ∉ C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hNoE : ∀ v ∈ geExposableFinset K C, ¬ AreCompatible K q v)
    (hmNe : minLights K ((insert q C : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ≠
      minLights K (C : Set (Fin d → ℝ)))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1) :
    let Z : Finset (Fin d → ℝ) := insert q C
    let R : Finset (Fin d → ℝ) := geRemainderFinset K C
    let Z' : Finset (Fin d → ℝ) := insert q R
    Even R.card ∧
    HasPerfectMatching (compatGraph K R) ∧
    minLights K (Z' : Set (Fin d → ℝ)) = R.card / 2 + 1 ∧
    ((minLights K (Z' : Set (Fin d → ℝ)) : ℝ) ≤ translateEnvelope μ (Z' : Set (Fin d → ℝ)) →
      (minLights K (Z : Set (Fin d → ℝ)) : ℝ) ≤ translateEnvelope μ (Z : Set (Fin d → ℝ))) ∧
    (StrictnessHypotheses K Z μ →
      (minLights K (Z' : Set (Fin d → ℝ)) : ℝ) ≤ translateEnvelope μ (Z' : Set (Fin d → ℝ)) →
      (StrictnessHypotheses K Z' μ →
        (minLights K (Z' : Set (Fin d → ℝ)) : ℝ) < translateEnvelope μ (Z' : Set (Fin d → ℝ))) →
      (minLights K (Z : Set (Fin d → ℝ)) : ℝ) < translateEnvelope μ (Z : Set (Fin d → ℝ))) := by
  let Z := insert q C
  let E := geExposableFinset K C
  let R := geRemainderFinset K C
  let Z' := insert q R
  let T := E ∪ Z'
  have hEC : E ⊆ C := fun _ hx => (mem_geE.mp hx).1
  have hRC : R ⊆ C := fun _ hx => (mem_geR.mp hx).1
  have hEZ : E ⊆ Z := hEC.trans (Finset.subset_insert _ _)
  have hZ'Z : Z' ⊆ Z := Finset.insert_subset_insert q hRC
  have hTZ : T ⊆ Z := Finset.union_subset hEZ hZ'Z
  have hE := front_subset hC hEC
  have hZ := front_insert hC hq
  have hZ' := front_insert (front_subset hC hRC) hq
  have hp : HasPerfectMatching (compatGraph K R) := remainder_perfect C
  have heven := remainder_even hp
  have hmR : minLights K (Z' : Set (Pt d)) = R.card / 2 + 1 :=
    remainder_light_increment hd hK hC hq hTF hmNe
  have hGE := gallai_edmonds_structure (compatGraph K C)
  have hdisj : Disjoint E Z' := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    rcases Finset.mem_insert.mp hx' with rfl | hr
    · exact hqC (hEC hx)
    · obtain ⟨_, _, he⟩ := mem_geE.mp hx
      obtain ⟨_, _, hr'⟩ := mem_geR.mp hr
      exact hr'.1 he
  have hno : ∀ a ∈ E, ∀ b ∈ Z', ¬ AreCompatible K a b := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hNoE a ha (compat_symm hab)
    · obtain ⟨_, haC, he⟩ := mem_geE.mp ha
      obtain ⟨_, hbC, hr⟩ := mem_geR.mp hb
      exact hGE.2.2.1 ⟨a, haC⟩ he ⟨b, hbC⟩ hr hab
  have hsplit := envelope_split hK hE hZ' hdisj hno μ hμ
  have hmono := env_mono μ hTZ
  have hbound := ge_size_bound hd hK hC hTF
  have hinc := light_insert_le hd hK hC hq
  have hcost : minLights K (Z : Set (Pt d)) ≤
      minLights K (E : Set (Pt d)) + minLights K (Z' : Set (Pt d)) := by
    change minLights K (C : Set (Pt d)) ≤ minLights K (E : Set (Pt d)) +
      R.card / 2 at hbound
    change minLights K (Z : Set (Pt d)) ≤ minLights K (C : Set (Pt d)) + 1 at hinc
    omega
  have hcost' : (minLights K (Z : Set (Pt d)) : ℝ) ≤
      (minLights K (E : Set (Pt d)) : ℝ) +
      (minLights K (Z' : Set (Pt d)) : ℝ) := by exact_mod_cast hcost
  have hcor := corollary_1_3_proof hd hK hE (tf_subset hTF hEC) μ hμ
  have hew := hcor.1
  change translateEnvelope μ (E : Set (Pt d)) + translateEnvelope μ (Z' : Set (Pt d)) ≤
    translateEnvelope μ (T : Set (Pt d)) at hsplit
  refine ⟨heven, hp, hmR, ?_, ?_⟩
  · intro hw
    exact hcost'.trans ((add_le_add hew hw).trans (hsplit.trans hmono))
  · intro hs hw hstrict
    by_cases hsub : Z ⊆ T
    · obtain ⟨a, ha, b, hb, hab⟩ := hs.2.1
      rcases Finset.mem_union.mp (hsub ha) with haE | haR
      · rcases Finset.mem_union.mp (hsub hb) with hbE | hbR
        · have hes := hcor.2
            ⟨convpos_subset hs.1 hEZ, ⟨a, haE, b, hbE, hab⟩, hs.2.2⟩
          exact lt_of_le_of_lt hcost'
            (lt_of_lt_of_le (add_lt_add_of_lt_of_le hes hw) (hsplit.trans hmono))
        · exact (hno a haE b hbR hab).elim
      · rcases Finset.mem_union.mp (hsub hb) with hbE | hbR
        · exact (hno b hbE a haR (compat_symm hab)).elim
        · have hrs := hstrict
            ⟨convpos_subset hs.1 hZ'Z, ⟨a, haR, b, hbR, hab⟩, hs.2.2⟩
          exact lt_of_le_of_lt hcost'
            (lt_of_lt_of_le (add_lt_add_of_le_of_lt hew hrs) (hsplit.trans hmono))
    · have hex : ∃ x ∈ Z, x ∉ T := by
        by_contra! h
        exact hsub (fun x hx => h x hx)
      obtain ⟨x, hx, hxT⟩ := hex
      have hexp := env_exposure_subset hd hK hZ μ hμ hs hTZ hx hxT
      exact lt_of_le_of_lt (hcost'.trans ((add_le_add hew hw).trans hsplit)) hexp

private lemma supported_not_allowed {K : Set (Pt d)}
    (hK : IsConvexBody K) {R : Finset (Pt d)} {q : Pt d}
    (hR : (R : Set (Pt d)) ⊆ frontier K)
    (hm : minLights K ((insert q R : Finset (Pt d)) : Set (Pt d)) = R.card / 2 + 1)
    {M : Finset (Sym2 R)} (hp : IsPerfectGraphMatching (compatGraph K R) M)
    {x y : R} (he : s(x, y) ∈ M) :
    ¬ IsSupportedPair K q x.1 y.1 := by
  rintro ⟨_, u, hx, hy, hq⟩
  let N := M.erase s(x, y)
  have hN := matching_subset hp.1 (Finset.erase_subset s(x, y) M)
  have hcov := matching_cover (Z := insert q R) hK hR hN ∅ {u}
    (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Or.inl ⟨u, Finset.mem_singleton_self _, hq⟩
      · let w : R := ⟨z, hz⟩
        obtain ⟨e, heM, hwe⟩ := hp.2 w
        by_cases heq : e = s(x, y)
        · rw [heq] at hwe
          left
          refine ⟨u, Finset.mem_singleton_self _, ?_⟩
          change Illuminates K u w.1
          rcases Sym2.mem_iff.mp hwe with h | h
          · rw [h]; exact hx
          · rw [h]; exact hy
        · exact Or.inr ⟨w, rfl, Or.inr
            ⟨e, Finset.mem_erase.mpr ⟨heq, heM⟩, hwe⟩⟩)
  have hc := perfect_card hp
  rw [Fintype.card_coe] at hc
  rw [Finset.card_singleton, Finset.card_empty, Finset.card_erase_of_mem he] at hcov
  have hpos := Finset.card_pos.mpr ⟨_, he⟩
  omega

private lemma no_supported_perfect {K : Set (Pt d)}
    (hK : IsConvexBody K) {R : Finset (Pt d)} {q : Pt d}
    (hR : (R : Set (Pt d)) ⊆ frontier K)
    (hm : minLights K ((insert q R : Finset (Pt d)) : Set (Pt d)) = R.card / 2 + 1)
    (hno : ¬ HasPerfectMatching (unblockedGraph K {q} R)) :
    ¬ HasPerfectMatching (supportedUnblockedGraph K q R) := by
  rintro ⟨M, hM, hsat⟩
  have hg : IsPerfectGraphMatching (compatGraph K R) M := by
    refine ⟨⟨?_, hM.2⟩, hsat⟩
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have h : (supportedUnblockedGraph K q R).Adj x y := hM.1 _ he
      rcases h with h | ⟨hne, u, hx, hy, _⟩
      · exact h.1
      · exact ⟨hne, u, hx, hy⟩
  apply hno
  refine ⟨M, ⟨?_, hM.2⟩, hsat⟩
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h : (supportedUnblockedGraph K q R).Adj x y := hM.1 _ he
    rcases h with ⟨hc, hb⟩ | hs
    · refine ⟨hc, ?_⟩
      intro p hp
      rw [Finset.mem_singleton.mp hp]
      exact hb
    · exact (supported_not_allowed hK hR hm hg he hs).elim

private lemma inactive_props {K : Set (Pt d)} {A : Finset (Pt d)} {q t : Pt d}
    (hq : q ∈ frontier K) (ht : t ∈ interior K)
    (hTF : IsTriangleFree (compatGraph K A)) :
    let I := inactiveSet K {q} A t
    I.card ≤ 2 ∧
    ∀ x ∈ I, ∀ y ∈ I, x ≠ y → IsSupportedPair K q x y := by
  let I := inactiveSet K {q} A t
  have hIA : I ⊆ A := fun _ hx => (mem_inactive.mp hx).1
  have hl : ∀ x ∈ I, Illuminates K (t - q) x := by
    intro x hx
    obtain ⟨_, p, hp, h⟩ := mem_inactive.mp hx
    rwa [Finset.mem_singleton.mp hp] at h
  have hp : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → IsSupportedPair K q x y := by
    intro x hx y hy hne
    exact ⟨hne, t - q, hl x hx, hl y hy, light_sub hq ht⟩
  refine ⟨?_, hp⟩
  change I.card ≤ 2
  by_cases hsmall : I.card ≤ 1
  · exact hsmall.trans (by decide)
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
  have hsub : I ⊆ {x, y} := by
    intro z hz
    by_cases hzx : z = x
    · simp [hzx]
    by_cases hzy : z = y
    · simp [hzy]
    exact (hTF ⟨x, hIA hx⟩ ⟨y, hIA hy⟩ ⟨z, hIA hz⟩
      ⟨hxy, t - q, hl x hx, hl y hy⟩
      ⟨Ne.symm hzy, t - q, hl y hy, hl z hz⟩
      ⟨Ne.symm hzx, t - q, hl x hx, hl z hz⟩).elim
  exact (Finset.card_le_card hsub).trans (by simp [hxy])

private lemma active_odd_bound {K : Set (Pt d)} {A : Finset (Pt d)} {q t : Pt d}
    (hq : q ∈ frontier K) (ht : t ∈ interior K)
    (hTF : IsTriangleFree (compatGraph K A))
    {b : ℕ} (ho : b + 2 ≤ oddComponentsCount (supportedUnblockedGraph K q A)) :
    let W := activeSet K {q} A t
    A.card + b ≤ W.card + oddComponentsCount (unblockedGraph K {q} W) := by
  let I := inactiveSet K {q} A t
  let W := activeSet K {q} A t
  let H := unblockedGraph K {q} W
  let L := supportedUnblockedGraph K q A
  have hIA : I ⊆ A := fun _ hx => (mem_inactive.mp hx).1
  have hWA : W ⊆ A := fun _ hx => (mem_active.mp hx).1
  have hc : A.card = W.card + I.card := by
    have hle := Finset.card_le_card hIA
    have he : W = A \ I := by
      ext x
      simp only [W, I, activeSet, Finset.mem_sdiff]
    rw [he, Finset.card_sdiff_of_subset hIA]
    omega
  let f : ↥W → ↥A := fun x => ⟨x.1, hWA x.2⟩
  have hf : Function.Injective f := by
    intro x y h
    have he := congrArg (fun z : ↥A => z.1) h
    exact Subtype.ext he
  have ha : ∀ x y, H.Adj x y → L.Adj (f x) (f y) := by
    intro x y h
    exact Or.inl ⟨h.1, h.2 q (Finset.mem_singleton_self _)⟩
  have hI := inactive_props hq ht hTF
  have hmiss : ∀ x : A, x ∉ Set.range f → x.1 ∈ I := by
    intro x hx
    by_contra hn
    exact hx ⟨⟨x.1, mem_active.mpr ⟨x.2, hn⟩⟩, rfl⟩
  have hodd := odd_embedding H L f hf ha I.card
    (by simpa using hc) hI.1
    (by
      intro _ x y hx hy hne
      exact Or.inr (hI.2 x.1 (hmiss x hx) y.1 (hmiss y hy)
        (fun he => hne (Subtype.ext he))))
  have hsmall : I.card ≤ 2 := hI.1
  change b + 2 ≤ oddComponentsCount L at ho
  change A.card + b ≤ W.card + oddComponentsCount H
  omega

private lemma singleton_front {K : Set (Pt d)} {q : Pt d} (hq : q ∈ frontier K) :
    (({q} : Finset (Pt d)) : Set (Pt d)) ⊆ frontier K := by
  simpa using hq

private lemma singleton_disjoint {A : Finset (Pt d)} {q : Pt d} (hq : q ∉ A) :
    Disjoint ({q} : Finset (Pt d)) A := by
  simpa using hq

private lemma finite_to_envelope {K : Set (Pt d)} {A : Finset (Pt d)}
    {q : Pt d} (μ : Measure (Pt d)) [IsProbabilityMeasure μ]
    (hμ : μ (interior K) = 1)
    {Ω : Set (Pt d)} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ interior K)
    (b c : ℝ)
    (hfin : ∀ F : Finset (Pt d), (F : Set (Pt d)) ⊆ interior K →
      b * (F.card : ℝ) + c * ((F.filter (fun t => t ∈ Ω)).card : ℝ) ≤
        (((F + A).filter (fun x =>
          x ∉ interior K + (({q} : Finset (Pt d)) : Set (Pt d)))).card : ℝ)) :
    b + 1 + c * (μ Ω).toReal ≤
      translateEnvelope μ ((insert q A : Finset (Pt d)) : Set (Pt d)) := by
  have htot : ∀ F : Finset (Pt d), (F : Set (Pt d)) ⊆ interior K →
      (b + 1) * (F.card : ℝ) + c * ((F.filter (fun t => t ∈ Ω)).card : ℝ) ≤
        ((F + insert q A).card : ℝ) := by
    intro F hF
    let D := (F + A).filter (fun x =>
      x ∉ interior K + (({q} : Finset (Pt d)) : Set (Pt d)))
    let Q := F.image (fun t => t + q)
    have hQD : Disjoint Q D := by
      apply Finset.disjoint_left.mpr
      intro x hx hd
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hd).2
        ⟨t, hF ht, q, Finset.mem_singleton_self _, rfl⟩
    have hsub : Q ∪ D ⊆ F + insert q A := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_add.mpr ⟨t, ht, q, Finset.mem_insert_self _ _, rfl⟩
      · obtain ⟨t, ht, a, ha, rfl⟩ :=
          Finset.mem_add.mp (Finset.mem_filter.mp hx).1
        exact Finset.mem_add.mpr ⟨t, ht, a, Finset.mem_insert_of_mem ha, rfl⟩
    have hc := Finset.card_le_card hsub
    have hqc : Q.card = F.card := Finset.card_image_of_injective _
      (fun _ _ h => add_right_cancel h)
    rw [Finset.card_union_of_disjoint hQD, hqc] at hc
    have hc' : (F.card : ℝ) + (D.card : ℝ) ≤ ((F + insert q A).card : ℝ) := by
      exact_mod_cast hc
    have h := hfin F hF
    change b * (F.card : ℝ) + c * ((F.filter (fun t => t ∈ Ω)).card : ℝ) ≤
      (D.card : ℝ) at h
    linarith
  rw [translateEnvelope_eq_nt]
  refine HadwigerNoTriple.MeasurePass.lemma_L_pass
    (S := insert q A) (Finset.insert_nonempty _ _)
    isOpen_interior.measurableSet hΩ.measurableSet hΩK (b + 1) c ?_ μ inferInstance hμ
  intro F hF
  apply (htot F hF).trans
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  simpa only [Finset.mem_add] using hx

private lemma weak_odd (hd : 1 ≤ d) {K : Set (Pt d)}
    (hK : IsConvexBody K) {A : Finset (Pt d)} {q : Pt d}
    (hA : (A : Set (Pt d)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqA : q ∉ A)
    (hTF : IsTriangleFree (compatGraph K A))
    (μ : Measure (Pt d)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1)
    {b : ℕ} (ho : b + 2 ≤ oddComponentsCount (supportedUnblockedGraph K q A)) :
    ((A.card : ℝ) + (b : ℝ)) / 2 + 1 ≤
      translateEnvelope μ ((insert q A : Finset (Pt d)) : Set (Pt d)) := by
  have hz := (slotPenalty_bounds hd hK (singleton_front hq) hA
    (singleton_disjoint hqA) hTF (Finset.Subset.refl A)).1 (by simp)
  have hfin : ∀ F : Finset (Pt d), (F : Set (Pt d)) ⊆ interior K →
      (((A.card : ℝ) + (b : ℝ)) / 2) * (F.card : ℝ) +
        0 * ((F.filter (fun t => t ∈ interior K)).card : ℝ) ≤
        (((F + A).filter (fun x => x ∉ interior K +
          (({q} : Finset (Pt d)) : Set (Pt d)))).card : ℝ) := by
    intro F hF
    have hbound := finite_integrated_bound hd hK (singleton_front hq)
      hA (singleton_disjoint hqA) hTF (Finset.Subset.refl A) F hF
    rw [zero_mul, add_zero]
    apply le_trans _ hbound
    calc
      _ = ∑ _t ∈ F, (((A.card : ℝ) + (b : ℝ)) / 2) := by
        simp [mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro t ht
        rw [hz t (hF ht), Nat.cast_zero, sub_zero]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        have hpoint := active_odd_bound hq (hF ht) hTF ho
        dsimp only at hpoint
        exact_mod_cast hpoint
  simpa using finite_to_envelope (A := A) (q := q) μ hμ isOpen_interior
    (Set.Subset.rfl) (((A.card : ℝ) + (b : ℝ)) / 2) 0 hfin

private lemma tutte_barrier {K : Set (Pt d)} {R : Finset (Pt d)} {q : Pt d}
    (heven : Even R.card)
    (hno : ¬ HasPerfectMatching (supportedUnblockedGraph K q R)) :
    ∃ A : Finset (Pt d), A ⊆ R ∧
      R.card - A.card + 2 ≤ oddComponentsCount (supportedUnblockedGraph K q A) := by
  let L := supportedUnblockedGraph K q R
  obtain ⟨B, hb⟩ := (tutte_berge L).2
  have hlt := no_perfect_bound hno
  change 2 * maxMatchingSize L < Fintype.card R at hlt
  rw [Fintype.card_coe] at hb hlt
  obtain ⟨k, hk⟩ := heven
  let D := B.image (fun x : R => x.1)
  let A := R \ D
  have hDR : D ⊆ R := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.2
  have hD : D.card = B.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hAR : A ⊆ R := Finset.sdiff_subset
  have hc : A.card = R.card - B.card := by
    dsimp [A]
    rw [Finset.card_sdiff_of_subset hDR, hD]
  let S := {x : R | x ∉ B}
  let f : ↥A → ↥S := fun x =>
    ⟨⟨x.1, hAR x.2⟩, by
      intro h
      exact (Finset.mem_sdiff.mp x.2).2 (Finset.mem_image.mpr
        ⟨⟨x.1, hAR x.2⟩, h, rfl⟩)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (congrArg (fun z : ↥S => z.1.1) h)
    · rintro ⟨x, hx⟩
      have hxD : x.1 ∉ D := by
        intro h
        obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
        have he' : y = x := Subtype.ext he
        exact hx (he' ▸ hy)
      exact ⟨⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxD⟩⟩, rfl⟩
  have hodd := odd_bijective (supportedUnblockedGraph K q A) (L.induce S)
    f hf (fun _ _ h => h)
  change 2 * maxMatchingSize L + oddComponentsCount (L.induce S) =
    R.card + B.card at hb
  have hble := Finset.card_le_univ B
  rw [Fintype.card_coe] at hble
  exact ⟨A, hAR, by omega⟩

private lemma patch_transfer (hd : 1 ≤ d) {K : Set (Pt d)}
    (hK : IsConvexBody K) {R : Finset (Pt d)} {q : Pt d}
    (hR : (R : Set (Pt d)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqR : q ∉ R)
    (hTF : IsTriangleFree (compatGraph K R))
    (μ : Measure (Pt d)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1)
    (hsupp : HasFullInteriorSupport K μ)
    {Ω : Set (Pt d)} (hopen : IsOpen Ω) (hsub : Ω ⊆ interior K) (hne : Ω.Nonempty)
    {c : ℝ} (hc : 0 < c)
    (hgain : ∀ F : Finset (Pt d), (F : Set (Pt d)) ⊆ interior K →
      ((R.card : ℝ) / 2) * (F.card : ℝ) +
        c * ((F.filter (fun t => t ∈ Ω)).card : ℝ) ≤
      ((activeOutputs K R q R F ∪ exclusiveInactiveOutputs K R q R F Ω).card : ℝ)) :
    (R.card : ℝ) / 2 + 1 <
      translateEnvelope μ ((insert q R : Finset (Pt d)) : Set (Pt d)) := by
  have hfin : ∀ F : Finset (Pt d), (F : Set (Pt d)) ⊆ interior K →
      ((R.card : ℝ) / 2) * (F.card : ℝ) +
        c * ((F.filter (fun t => t ∈ Ω)).card : ℝ) ≤
      (((F + R).filter (fun x => x ∉ interior K +
        (({q} : Finset (Pt d)) : Set (Pt d)))).card : ℝ) := by
    intro F hF
    apply (hgain F hF).trans
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_union.mp hx with ha | hi
    · simp only [activeOutputs, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product] at ha
      obtain ⟨⟨t, i⟩, ⟨⟨ht, hi⟩, hw⟩, rfl⟩ := ha
      have hav := (lemma_midpoint_digraph hd hK (singleton_front hq) hR
        (singleton_disjoint hqR) hTF hF).1 t ht i hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_add.mpr ⟨t, ht, i, hi, rfl⟩, hav⟩
    · simp only [exclusiveInactiveOutputs, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product] at hi
      obtain ⟨⟨t, i⟩, ⟨⟨ht, hi⟩, _, _, hav⟩, rfl⟩ := hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_add.mpr ⟨t, ht, i, hi, rfl⟩, ?_⟩
      rintro ⟨s, hs, p, hp, he⟩
      have hpq : p = q := Finset.mem_singleton.mp hp
      subst p
      apply hav
      refine ⟨s, hs, q, ?_, he⟩
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun h => hqR (h.symm ▸ hi), Or.inl trivial⟩
  have hm := finite_to_envelope (A := R) (q := q) μ hμ hopen hsub
    ((R.card : ℝ) / 2) c hfin
  have hpos := ENNReal.toReal_pos (ne_of_gt (hsupp Ω hopen hsub hne))
    (measure_ne_top μ Ω)
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos hc hpos)) hm

private lemma odd_remove_pair {K : Set (Pt d)} {R : Finset (Pt d)} {q a i : Pt d}
    (ha : a ∈ R) (hi : i ∈ R) (hai : a ≠ i)
    (he : (supportedUnblockedGraph K q R).Adj ⟨a, ha⟩ ⟨i, hi⟩) :
    oddComponentsCount (supportedUnblockedGraph K q R) ≤
      oddComponentsCount (supportedUnblockedGraph K q ((R.erase a).erase i)) := by
  let A := (R.erase a).erase i
  have hAR : A ⊆ R := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  let f : ↥A → ↥R := fun x => ⟨x.1, hAR x.2⟩
  have hf : Function.Injective f := by
    intro x y h
    have he := congrArg (fun z : ↥R => z.1) h
    exact Subtype.ext he
  have hmissing : ∀ x : R, x ∉ Set.range f → x.1 = a ∨ x.1 = i := by
    intro x hx
    by_cases hxa : x.1 = a
    · exact Or.inl hxa
    by_cases hxi : x.1 = i
    · exact Or.inr hxi
    exact (hx ⟨⟨x.1, Finset.mem_erase.mpr
      ⟨hxi, Finset.mem_erase.mpr ⟨hxa, x.2⟩⟩⟩, rfl⟩).elim
  have hia : i ∈ R.erase a := Finset.mem_erase.mpr ⟨hai.symm, hi⟩
  have hcard : R.card = A.card + 2 := by
    have hpos := Finset.card_pos.mpr ⟨i, hia⟩
    dsimp [A]
    rw [Finset.card_erase_of_mem hia, Finset.card_erase_of_mem ha]
    rw [Finset.card_erase_of_mem ha] at hpos
    omega
  have h := odd_embedding (supportedUnblockedGraph K q A)
    (supportedUnblockedGraph K q R) f hf (fun _ _ h => h) 2
    (by simpa using hcard) (by omega)
    (by
      intro _ x y hx hy hne
      rcases hmissing x hx with hxa | hxi <;>
        rcases hmissing y hy with hya | hyi
      · exact (hne (Subtype.ext (hxa.trans hya.symm))).elim
      · have hx' : x = ⟨a, ha⟩ := Subtype.ext hxa
        have hy' : y = ⟨i, hi⟩ := Subtype.ext hyi
        rw [hx', hy']
        exact he
      · have hx' : x = ⟨i, hi⟩ := Subtype.ext hxi
        have hy' : y = ⟨a, ha⟩ := Subtype.ext hya
        rw [hx', hy']
        exact he.symm
      · exact (hne (Subtype.ext (hxi.trans hyi.symm))).elim)
  simpa [A] using h

private lemma singleton_envelope {K : Set (Pt d)} (hK : IsConvexBody K)
    {a : Pt d} (ha : a ∈ frontier K)
    (μ : Measure (Pt d)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1) :
    translateEnvelope μ (({a} : Finset (Pt d)) : Set (Pt d)) = 1 := by
  have hKn := isConvexBody_iff_nt.mp hK
  rw [translateEnvelope_eq_nt]
  simpa using HadwigerNoTriple.translateEnvelope_eq_card_of_pairwise_antipodal hKn
    (X := {a}) ((singleton_front ha).trans hKn.frontier_subset)
    (by
      intro x hx y hy hne
      exact (hne ((Finset.mem_singleton.mp hx).trans
        (Finset.mem_singleton.mp hy).symm)).elim) μ hμ

private lemma dominated_strict (hd : 1 ≤ d) {K : Set (Pt d)}
    (hK : IsConvexBody K) {R : Finset (Pt d)} {q : Pt d}
    (hR : (R : Set (Pt d)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqR : q ∉ R)
    (hTF : IsTriangleFree (compatGraph K R))
    (hp : HasPerfectMatching (compatGraph K R))
    (hm : minLights K ((insert q R : Finset (Pt d)) : Set (Pt d)) = R.card / 2 + 1)
    (ho : 2 ≤ oddComponentsCount (supportedUnblockedGraph K q R))
    (μ : Measure (Pt d)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1)
    (hs : StrictnessHypotheses K (insert q R) μ)
    {a i : Pt d} (ha : a ∈ R) (hi : i ∈ R) (hai : a ≠ i)
    (hdom : ∀ u : Pt d, Illuminates K u a → Illuminates K u i) :
    (R.card : ℝ) / 2 + 1 <
      translateEnvelope μ ((insert q R : Finset (Pt d)) : Set (Pt d)) := by
  obtain ⟨t, ht⟩ := hK.2.2
  have hla := light_sub (hR ha) ht
  have haiC : AreCompatible K a i := ⟨hai, t - a, hla, hdom _ hla⟩
  have hunique : ∀ w ∈ R, AreCompatible K a w → w = i := by
    intro w hw haw
    by_contra hne
    obtain ⟨u, hua, huw⟩ := haw.2
    exact hTF ⟨a, ha⟩ ⟨i, hi⟩ ⟨w, hw⟩ haiC
      ⟨Ne.symm hne, u, hdom u hua, huw⟩ haw
  obtain ⟨M, hM⟩ := hp
  let x : R := ⟨a, ha⟩
  let y : R := ⟨i, hi⟩
  have hedge : s(x, y) ∈ M := by
    obtain ⟨e, he, hx⟩ := hM.2 x
    induction e using Sym2.inductionOn with
    | _ v w =>
      have hvw : AreCompatible K v.1 w.1 := hM.1.1 _ he
      rcases Sym2.mem_iff.mp hx with hxv | hxw
      · subst v
        have hwy : w = y := Subtype.ext (hunique w.1 w.2 hvw)
        rwa [hwy] at he
      · subst w
        have hvy : v = y := Subtype.ext (hunique v.1 v.2 (compat_symm hvw))
        rw [hvy] at he
        simpa [Sym2.eq_swap] using he
  have hnaq : ¬ AreCompatible K a q := by
    rintro ⟨_, u, hua, huq⟩
    exact supported_not_allowed hK hR hm hM hedge
      ⟨hai, u, hua, hdom u hua, huq⟩
  have hqi : q ≠ i := fun h => hqR (h.symm ▸ hi)
  have hqa : q ≠ a := fun h => hqR (h.symm ▸ ha)
  have hblk : a + i - q ∉ K := by
    intro h
    exact hnaq (compat_symm
      (lemma_midpoint_blocker hd hK (hR ha) (hR hi) hq hqa hqi haiC h).1)
  let A := (R.erase a).erase i
  let Z' := insert q A
  let T := ({a} : Finset (Pt d)) ∪ Z'
  have hAR : A ⊆ R := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hA := front_subset hR hAR
  have hqA : q ∉ A := fun h => hqR (hAR h)
  have hoA : 0 + 2 ≤ oddComponentsCount (supportedUnblockedGraph K q A) := by
    exact ho.trans (odd_remove_pair ha hi hai (Or.inl ⟨haiC, hblk⟩))
  have hw := weak_odd hd hK hA hq hqA (tf_subset hTF hAR) μ hμ hoA
  have hdisj : Disjoint ({a} : Finset (Pt d)) Z' := by
    apply singleton_disjoint
    simp [Z', A, hqa.symm, hai]
  have hno : ∀ v ∈ ({a} : Finset (Pt d)), ∀ w ∈ Z', ¬ AreCompatible K v w := by
    intro v hv w hw h
    rw [Finset.mem_singleton.mp hv] at h
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact hnaq h
    · exact (Finset.mem_erase.mp hw).1 (hunique w (hAR hw) h)
  have hsplit := envelope_split hK (singleton_front (hR ha))
    (front_insert hA hq) hdisj hno μ hμ
  rw [singleton_envelope hK (hR ha) μ hμ] at hsplit
  have hsub : T ⊆ insert q R := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rw [Finset.mem_singleton.mp hz]
      exact Finset.mem_insert_of_mem ha
    · exact Finset.insert_subset_insert q hAR hz
  have hiT : i ∉ T := by
    simp [T, Z', A, hai.symm, hqi.symm]
  have hexp := env_exposure_subset hd hK (front_insert hR hq) μ hμ hs hsub
    (Finset.mem_insert_of_mem hi) hiT
  have hia : i ∈ R.erase a := Finset.mem_erase.mpr ⟨hai.symm, hi⟩
  have hc : R.card = A.card + 2 := by
    have hpos := Finset.card_pos.mpr ⟨i, hia⟩
    dsimp [A]
    rw [Finset.card_erase_of_mem hia, Finset.card_erase_of_mem ha]
    rw [Finset.card_erase_of_mem ha] at hpos
    omega
  have hc' : (R.card : ℝ) = (A.card : ℝ) + 2 := by exact_mod_cast hc
  change 1 + translateEnvelope μ (Z' : Set (Pt d)) ≤
    translateEnvelope μ (T : Set (Pt d)) at hsplit
  change ((A.card : ℝ) + ↑(0 : ℕ)) / 2 + 1 ≤
    translateEnvelope μ (Z' : Set (Pt d)) at hw
  push_cast at hw
  linarith

private lemma avoiding_patch {K : Set (Pt d)} (hK : IsConvexBody K)
    {R : Finset (Pt d)} {q : Pt d} (hqR : q ∉ R)
    (hconv : InConvexPosition (insert q R)) :
    ∃ Ω : Set (Pt d), IsOpen Ω ∧ Ω ⊆ interior K ∧ Ω.Nonempty ∧
      ∀ t ∈ Ω, ∀ i ∈ R, t + i ∉ interior K + (({q} : Finset (Pt d)) : Set (Pt d)) := by
  have hqout := convpos_out hconv (Finset.mem_insert_self q R)
  rw [Finset.erase_insert hqR] at hqout
  have hcompact : IsCompact (convexHull ℝ (R : Set (Pt d))) := by
    apply Set.Finite.isCompact_convexHull
    exact R.finite_toSet
  have hclosed : IsClosed (convexHull ℝ (R : Set (Pt d))) :=
    hcompact.isClosed
  obtain ⟨ℓ, r, hqr, hr⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (R : Set (Pt d))) hclosed hqout
  have hri : ∀ i ∈ R, r < ℓ i := by
    intro i hi
    exact hr i (subset_convexHull ℝ (R : Set (Pt d)) hi)
  let S := ℓ '' interior K
  have hneS : S.Nonempty := hK.2.2.image ℓ
  have hb : BddAbove S :=
    (hK.2.1.image ℓ.continuous).bddAbove.mono (Set.image_mono interior_subset)
  let M := sSup S
  let Ω := interior K ∩ {t : Pt d | M - (r - ℓ q) < ℓ t}
  have hlt : M - (r - ℓ q) < M := by linarith
  obtain ⟨z, hz, hzlt⟩ := exists_lt_of_lt_csSup hneS hlt
  obtain ⟨t, ht, rfl⟩ := hz
  refine ⟨Ω, isOpen_interior.inter (isOpen_lt continuous_const ℓ.continuous),
    Set.inter_subset_left, ⟨t, ht, hzlt⟩, ?_⟩
  intro u hu i hi h
  obtain ⟨v, hv, p, hp, he⟩ := h
  have hpq : p = q := Finset.mem_singleton.mp hp
  subst p
  have hle : ℓ v ≤ M := le_csSup hb ⟨v, hv, rfl⟩
  have he' := congrArg ℓ he
  rw [map_add, map_add] at he'
  have hu' : M - (r - ℓ q) < ℓ u := hu.2
  linarith [hri i hi]

private lemma active_count_edgeless (hd : 1 ≤ d) {K : Set (Pt d)}
    (hK : IsConvexBody K) {R : Finset (Pt d)} {q : Pt d}
    (hR : (R : Set (Pt d)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqR : q ∉ R)
    (hTF : IsTriangleFree (compatGraph K R))
    (hno : ¬ ∃ u v : R, (unblockedGraph K {q} R).Adj u v)
    (F : Finset (Pt d)) (hF : (F : Set (Pt d)) ⊆ interior K) :
    (activeOutputs K R q R F).card = ∑ t ∈ F, (activeSet K {q} R t).card := by
  have hdg := lemma_midpoint_digraph hd hK (singleton_front hq) hR
    (singleton_disjoint hqR) hTF hF
  have harrow := hdg.2.2.2.2.2
  have hn : ∀ t ∈ F, ∀ j i, ¬ shiftArrow K {q} R F t j i := by
    intro t ht j i h
    have hi : i ∈ R := (mem_active.mp h.1).1
    have hj : j ∈ R := (mem_active.mp h.2.1).1
    exact hno ⟨⟨j, hj⟩, ⟨i, hi⟩, harrow t ht j i h⟩
  have he : ∀ t ∈ F, numDirectedPaths K {q} R F t = (activeSet K {q} R t).card := by
    intro t ht
    unfold numDirectedPaths
    congr 1
    ext i
    simp [isPathStart, hn t ht]
  have hcount := two_mul_activeOutputs_eq hd hK (singleton_front hq) hR
    (singleton_disjoint hqR) hTF hF
  have hsum : (∑ t ∈ F, ((activeSet K {q} R t).card + numDirectedPaths K {q} R F t)) =
      2 * ∑ t ∈ F, (activeSet K {q} R t).card := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [he t ht]
    omega
  rw [hsum] at hcount
  have hout : activeOutputsGen K {q} R F = activeOutputs K R q R F := by
    ext x
    simp only [activeOutputsGen, activeOutputs, Finset.mem_image,
      Finset.mem_filter, Finset.mem_product]
  rw [hout] at hcount
  omega

private lemma edgeless_strict (hd : 1 ≤ d) {K : Set (Pt d)}
    (hK : IsConvexBody K) {R : Finset (Pt d)} {q : Pt d}
    (hR : (R : Set (Pt d)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqR : q ∉ R)
    (hTF : IsTriangleFree (compatGraph K R))
    (ho : 2 ≤ oddComponentsCount (supportedUnblockedGraph K q R))
    (hno : ¬ ∃ u v : R, (unblockedGraph K {q} R).Adj u v)
    (μ : Measure (Pt d)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1)
    (hs : StrictnessHypotheses K (insert q R) μ) :
    (R.card : ℝ) / 2 + 1 <
      translateEnvelope μ ((insert q R : Finset (Pt d)) : Set (Pt d)) := by
  obtain ⟨Ω, hopen, hsub, hne, hav⟩ := avoiding_patch hK hqR hs.1
  have hR2 : 2 ≤ R.card := by
    have h := ho.trans (odd_le_card _)
    simpa using h
  have hbase : ∀ t ∈ interior K, R.card ≤ 2 * (activeSet K {q} R t).card := by
    intro t ht
    have h := active_odd_bound hq ht hTF (b := 0) ho
    have hle := odd_le_card (unblockedGraph K {q} (activeSet K {q} R t))
    rw [Fintype.card_coe] at hle
    dsimp only at h
    omega
  have hout : ∀ F : Finset (Pt d), (F : Set (Pt d)) ⊆ interior K →
      activeOutputs K R q R F ⊆
        (F + R).filter (fun x => x ∉ interior K +
          (({q} : Finset (Pt d)) : Set (Pt d))) := by
    intro F hF x hx
    simp only [activeOutputs, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product] at hx
    obtain ⟨⟨t, i⟩, ⟨⟨ht, hi⟩, hw⟩, rfl⟩ := hx
    have havoid := (lemma_midpoint_digraph hd hK (singleton_front hq) hR
      (singleton_disjoint hqR) hTF hF).1 t ht i hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_add.mpr ⟨t, ht, i, hi, rfl⟩, havoid⟩
  have htotal : ∀ F : Finset (Pt d), (F : Set (Pt d)) ⊆ interior K →
      ((R.card : ℝ) / 2) * (F.card : ℝ) ≤ (activeOutputs K R q R F).card := by
    intro F hF
    rw [active_count_edgeless hd hK hR hq hqR hTF hno F hF]
    push_cast
    calc
      _ = ∑ _t ∈ F, (R.card : ℝ) / 2 := by simp [mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro t ht
        have h : (R.card : ℝ) ≤ 2 * ((activeSet K {q} R t).card : ℝ) := by
          exact_mod_cast hbase t (hF ht)
        linarith
  by_cases hex : ∃ t ∈ Ω, ∃ i ∈ R, Illuminates K (t - q) i
  · obtain ⟨t₀, ht₀, i, hi, hli⟩ := hex
    let W := Ω ∩ {t : Pt d | Illuminates K (t - q) i}
    have hW : IsOpen W := by
      have hdir : IsOpen {v : Pt d | Illuminates K v i} := by
        simpa only [illuminates_iff_nt] using
          HadwigerNoTriple.isOpen_illuminating_dirs K i
      exact hopen.inter (hdir.preimage (continuous_id.sub continuous_const))
    have hWK : W ⊆ interior K := Set.inter_subset_left.trans hsub
    have hWne : W.Nonempty := ⟨t₀, ht₀, hli⟩
    have hfin : ∀ F : Finset (Pt d), (F : Set (Pt d)) ⊆ interior K →
        ((R.card : ℝ) / 2) * (F.card : ℝ) +
          1 * ((F.filter (fun t => t ∈ W)).card : ℝ) ≤
        (((F + R).filter (fun x => x ∉ interior K +
          (({q} : Finset (Pt d)) : Set (Pt d)))).card : ℝ) := by
      intro F hF
      let T := F.filter (fun t => t ∈ W)
      let D := T.image (fun t => t + i)
      let O := activeOutputs K R q R F
      have hcD : D.card = T.card := Finset.card_image_of_injective _
        (fun _ _ h => add_right_cancel h)
      have hdisj : Disjoint O D := by
        apply Finset.disjoint_left.mpr
        intro x hx hxD
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hxD
        obtain ⟨htF, htW⟩ := Finset.mem_filter.mp ht
        simp only [O, activeOutputs, Finset.mem_image, Finset.mem_filter,
          Finset.mem_product] at hx
        obtain ⟨⟨s, j⟩, ⟨⟨hsF, hj⟩, hw⟩, he⟩ := hx
        change s + j = t + i at he
        by_cases hij : i = j
        · subst j
          have hst := add_right_cancel he
          subst s
          exact (mem_active.mp hw).2
            (mem_inactive.mpr ⟨hi, q, Finset.mem_singleton_self _, htW.2⟩)
        · have hu := lemma_midpoint_unblocked hd hK (singleton_front hq) hR
            (hF htF) (hF hsF) hi hj hij hw he.symm
          exact hno ⟨⟨i, hi⟩, ⟨j, hj⟩, hu⟩
      have hsub' : O ∪ D ⊆ (F + R).filter (fun x => x ∉ interior K +
          (({q} : Finset (Pt d)) : Set (Pt d))) := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact hout F hF hx
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨htF, htW⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_add.mpr ⟨t, htF, i, hi, rfl⟩,
            hav t htW.1 i hi⟩
      have hcard := Finset.card_le_card hsub'
      rw [Finset.card_union_of_disjoint hdisj, hcD] at hcard
      rw [one_mul]
      apply (add_le_add (htotal F hF) (le_refl (T.card : ℝ))).trans
      exact_mod_cast hcard
    have hm := finite_to_envelope (A := R) (q := q) μ hμ hW hWK
      ((R.card : ℝ) / 2) 1 (by
        intro F hF
        refine le_trans ?_ (hfin F hF)
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro t ht
        simpa only [Finset.mem_filter] using ht)
    have hpos := ENNReal.toReal_pos (ne_of_gt (hs.2.2 W hW hWK hWne))
      (measure_ne_top μ W)
    linarith
  · have hfull : ∀ t ∈ Ω, activeSet K {q} R t = R := by
      intro t ht
      ext i
      constructor
      · exact fun h => (mem_active.mp h).1
      · intro hi
        apply mem_active.mpr
        refine ⟨hi, ?_⟩
        intro h
        obtain ⟨_, p, hp, hl⟩ := mem_inactive.mp h
        rw [Finset.mem_singleton.mp hp] at hl
        exact hex ⟨t, ht, i, hi, hl⟩
    have hfin : ∀ F : Finset (Pt d), (F : Set (Pt d)) ⊆ interior K →
        ((R.card : ℝ) / 2) * (F.card : ℝ) +
          1 * ((F.filter (fun t => t ∈ Ω)).card : ℝ) ≤
        (((F + R).filter (fun x => x ∉ interior K +
          (({q} : Finset (Pt d)) : Set (Pt d)))).card : ℝ) := by
      intro F hF
      apply le_trans _ (Nat.cast_le.mpr (Finset.card_le_card (hout F hF)))
      rw [active_count_edgeless hd hK hR hq hqR hTF hno F hF]
      push_cast
      calc
        _ = ∑ t ∈ F, ((R.card : ℝ) / 2 + if t ∈ Ω then (1 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib]
          simp [← Finset.sum_filter, mul_comm]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro t ht
          by_cases htΩ : t ∈ Ω
          · rw [if_pos htΩ, hfull t htΩ]
            have hr : (2 : ℝ) ≤ R.card := by exact_mod_cast hR2
            linarith
          · rw [if_neg htΩ]
            have h : (R.card : ℝ) ≤ 2 * ((activeSet K {q} R t).card : ℝ) := by
              exact_mod_cast hbase t (hF ht)
            linarith
    have hm := finite_to_envelope (A := R) (q := q) μ hμ hopen hsub
      ((R.card : ℝ) / 2) 1 hfin
    have hpos := ENNReal.toReal_pos (ne_of_gt (hs.2.2 Ω hopen hsub hne))
      (measure_ne_top μ Ω)
    linarith

private lemma even_cast_half {n : ℕ} (he : Even n) :
    ((n / 2 + 1 : ℕ) : ℝ) = (n : ℝ) / 2 + 1 := by
  obtain ⟨k, hk⟩ := he
  have hdiv : n / 2 = k := by omega
  rw [hdiv, hk]
  push_cast
  ring

private lemma odd_strict (hd : 1 ≤ d) {K : Set (Pt d)}
    (hK : IsConvexBody K) {R : Finset (Pt d)} {q : Pt d}
    (hR : (R : Set (Pt d)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqR : q ∉ R)
    (hTF : IsTriangleFree (compatGraph K R))
    (heven : Even R.card)
    (hp : HasPerfectMatching (compatGraph K R))
    (hm : minLights K ((insert q R : Finset (Pt d)) : Set (Pt d)) = R.card / 2 + 1)
    (ho : 2 ≤ oddComponentsCount (supportedUnblockedGraph K q R))
    (μ : Measure (Pt d)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1)
    (hs : StrictnessHypotheses K (insert q R) μ) :
    (R.card : ℝ) / 2 + 1 <
      translateEnvelope μ ((insert q R : Finset (Pt d)) : Set (Pt d)) := by
  by_cases hnd : NonDomination K (insert q R) R
  · by_cases hedge : ∃ u v : R, (unblockedGraph K {q} R).Adj u v
    · obtain ⟨Ω, hopen, hsub, hne, c, hc, hgain⟩ :=
        prop_sparse_step3_strict hd hK hR hq hqR hTF heven ho hedge hs.1 hnd
      exact patch_transfer hd hK hR hq hqR hTF μ hμ hs.2.2 hopen hsub hne hc hgain
    · exact edgeless_strict hd hK hR hq hqR hTF ho hedge μ hμ hs
  · unfold NonDomination at hnd
    push Not at hnd
    obtain ⟨i, hi, a, ha, hai, hdom⟩ := hnd
    rcases Finset.mem_insert.mp ha with rfl | ha
    · have hleaf := lemma_leaf_part1 hd hK hR hq hqR hTF μ hμ hs hi hdom
      rwa [hm, even_cast_half heven] at hleaf
    · exact dominated_strict hd hK hR hq hqR hTF hp hm ho μ hμ hs ha hi hai hdom

private lemma step3 (hd : 1 ≤ d) {K : Set (Pt d)}
    (hK : IsConvexBody K) {R : Finset (Pt d)} {q : Pt d}
    (hR : (R : Set (Pt d)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqR : q ∉ R)
    (hTF : IsTriangleFree (compatGraph K R))
    (heven : Even R.card)
    (hp : HasPerfectMatching (compatGraph K R))
    (hm : minLights K ((insert q R : Finset (Pt d)) : Set (Pt d)) = R.card / 2 + 1)
    (hno : ¬ HasPerfectMatching (unblockedGraph K {q} R))
    (μ : Measure (Pt d)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1) :
    (minLights K ((insert q R : Finset (Pt d)) : Set (Pt d)) : ℝ) ≤
      translateEnvelope μ ((insert q R : Finset (Pt d)) : Set (Pt d)) ∧
    (StrictnessHypotheses K (insert q R) μ →
      (minLights K ((insert q R : Finset (Pt d)) : Set (Pt d)) : ℝ) <
        translateEnvelope μ ((insert q R : Finset (Pt d)) : Set (Pt d))) := by
  have hnL := no_supported_perfect hK hR hm hno
  obtain ⟨A, hAR, ho⟩ := tutte_barrier heven hnL
  have hA := front_subset hR hAR
  have hqA : q ∉ A := fun h => hqR (hAR h)
  have hw := weak_odd hd hK hA hq hqA (tf_subset hTF hAR) μ hμ ho
  have hcard := Finset.card_le_card hAR
  have hc : (A.card : ℝ) + ((R.card - A.card : ℕ) : ℝ) = (R.card : ℝ) := by
    rw [Nat.cast_sub hcard]
    ring
  rw [hc] at hw
  have hsub : insert q A ⊆ insert q R := Finset.insert_subset_insert q hAR
  rw [hm, even_cast_half heven]
  refine ⟨hw.trans (env_mono μ hsub), ?_⟩
  intro hs
  by_cases heq : A = R
  · subst A
    simp only [Nat.sub_self, zero_add] at ho
    exact odd_strict hd hK hR hq hqR hTF heven hp hm ho μ hμ hs
  · have hex : ∃ x ∈ R, x ∉ A := by
      by_contra! h
      exact heq (Finset.Subset.antisymm hAR (fun x hx => h x hx))
    obtain ⟨x, hx, hxA⟩ := hex
    have hx' : x ∉ insert q A := by
      intro h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact hqR hx
      · exact hxA h
    exact lt_of_le_of_lt hw (env_exposure_subset hd hK (front_insert hR hq)
      μ hμ hs hsub (Finset.mem_insert_of_mem hx) hx')

theorem theorem_1_4_part1_proof (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqC : q ∉ C)
    (hTF : IsTriangleFree (compatGraph K C))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1)
    (hCase1 : (∃ v ∈ geExposableFinset K C, AreCompatible K q v) ∨
      minLights K ((insert q C : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) =
        minLights K (C : Set (Fin d → ℝ)) ∨
      ¬ HasPerfectMatching (unblockedGraph K {q} (geRemainderFinset K C))) :
    let Z : Finset (Fin d → ℝ) := insert q C
    (minLights K (Z : Set (Fin d → ℝ)) : ℝ) ≤ translateEnvelope μ (Z : Set (Fin d → ℝ)) ∧
    (StrictnessHypotheses K Z μ →
      (minLights K (Z : Set (Fin d → ℝ)) : ℝ) < translateEnvelope μ (Z : Set (Fin d → ℝ))) := by
  by_cases heq : minLights K ((insert q C : Finset (Pt d)) : Set (Pt d)) =
      minLights K (C : Set (Pt d))
  · exact equal_case hd hK hC hq hqC hTF μ hμ heq
  have hNoE : ∀ v ∈ geExposableFinset K C, ¬ AreCompatible K q v := by
    intro v hv h
    exact heq (exposable_equal hd hK hC hq hTF ⟨v, hv, h⟩)
  have hno : ¬ HasPerfectMatching (unblockedGraph K {q} (geRemainderFinset K C)) := by
    rcases hCase1 with ⟨v, hv, h⟩ | h | h
    · exact (hNoE v hv h).elim
    · exact (heq h).elim
    · exact h
  obtain ⟨heven, hp, hm, hlift, hstrict⟩ :=
    decomp_step2_reduce_to_R hd hK hC hq hqC hTF hNoE heq μ hμ
  let R := geRemainderFinset K C
  have hRC : R ⊆ C := fun _ hx => (mem_geR.mp hx).1
  have hR := front_subset hC hRC
  have hqR : q ∉ R := fun h => hqC (hRC h)
  obtain ⟨hw, hs⟩ := step3 hd hK hR hq hqR (tf_subset hTF hRC)
    heven hp hm hno μ hμ
  exact ⟨hlift hw, fun h => hstrict h hw hs⟩

end HadwigerCommonVertex.DecompPart1
