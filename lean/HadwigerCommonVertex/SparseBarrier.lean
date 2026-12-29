-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerCommonVertex.Integrated

open MeasureTheory Set Finset
open scoped Pointwise ENNReal Classical

@[expose] public section

namespace HadwigerCommonVertex.SparseBarrier

open HadwigerCommonVertex.FiniteReduction
open HadwigerCommonVertex.MidpointRoles
open HadwigerCommonVertex.Patches
open HadwigerCommonVertex.GallaiEdmonds
open HadwigerCommonVertex.Integrated

variable {d : ℕ}

private theorem boundary_light {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {x : Fin d → ℝ} (hx : x ∈ frontier K) :
    ∃ u, Illuminates K u x := by
  obtain ⟨t, ht⟩ := hK.2.2
  have hxt : x ≠ t := by
    intro h
    subst t
    exact hx.2 ht
  exact ⟨t - x, illuminates_iff_nt.mpr
    (HadwigerNoTriple.illuminates_sub_of_mem_interior hxt ht)⟩

private theorem compat_symm {K : Set (Fin d → ℝ)}
    {a b : Fin d → ℝ} (h : AreCompatible K a b) :
    AreCompatible K b a := by
  obtain ⟨u, hu, hv⟩ := h.2
  exact ⟨h.1.symm, u, hv, hu⟩

private theorem attained_cover (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {A : Finset (Fin d → ℝ)}
    (hA : (A : Set (Fin d → ℝ)) ⊆ frontier K) :
    ∃ U : Finset (Fin d → ℝ),
      U.card = minLights K (A : Set (Fin d → ℝ)) ∧
      IlluminatesSet K U (A : Set (Fin d → ℝ)) := by
  have hdim : 1 ≤ Module.finrank ℝ (Fin d → ℝ) := by
    simpa using hd
  have hKn := isConvexBody_iff_nt.mp hK
  obtain ⟨U, hU, hu⟩ :=
    HadwigerNoTriple.exists_minLights_attained hdim hKn
      (hA.trans hKn.frontier_subset)
  exact ⟨U, hU.trans (minLights_eq_nt _ _).symm, illuminatesSet_iff_nt.mpr hu⟩

private theorem cover_upper {K : Set (Fin d → ℝ)}
    {A : Set (Fin d → ℝ)} {U : Finset (Fin d → ℝ)}
    (h : IlluminatesSet K U A) :
    minLights K A ≤ U.card := by
  rw [minLights_eq_nt]
  exact HadwigerNoTriple.minLights_le_of_illuminatesSet (illuminatesSet_iff_nt.mp h)

private theorem triangle_free_subset {K : Set (Fin d → ℝ)}
    {A C : Finset (Fin d → ℝ)} (hAC : A ⊆ C)
    (hTF : IsTriangleFree (compatGraph K C)) :
    IsTriangleFree (compatGraph K A) := by
  intro x y z hxy hyz hxz
  exact hTF ⟨x.1, hAC x.2⟩ ⟨y.1, hAC y.2⟩ ⟨z.1, hAC z.2⟩ hxy hyz hxz

private theorem insert_boundary {K : Set (Fin d → ℝ)}
    {C : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K) (hq : q ∈ frontier K) :
    ((insert q C : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hq
  · exact hC hx

private theorem dominated_delete_triangle_free {K : Set (Fin d → ℝ)}
    {C : Finset (Fin d → ℝ)} {q i : Fin d → ℝ}
    (hi : i ∈ C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hdom : ∀ v : Fin d → ℝ, Illuminates K v q → Illuminates K v i) :
    IsTriangleFree (compatGraph K ((insert q C).erase i)) := by
  let A := (insert q C).erase i
  let f : A → C := fun x =>
    if h : x.1 = q then ⟨i, hi⟩
    else ⟨x.1, (Finset.mem_insert.mp (Finset.mem_erase.mp x.2).2).resolve_left h⟩
  have hf (x y : A) (hxy : AreCompatible K x.1 y.1) :
      AreCompatible K (f x).1 (f y).1 := by
    obtain ⟨hne, u, hx, hy⟩ := hxy
    have hxi := (Finset.mem_erase.mp x.2).1
    have hyi := (Finset.mem_erase.mp y.2).1
    by_cases hxq : x.1 = q
    · have hyq : y.1 ≠ q := fun h => hne (hxq.trans h.symm)
      simp only [f, dif_pos hxq, dif_neg hyq]
      exact ⟨Ne.symm hyi, u, hdom u (hxq ▸ hx), hy⟩
    · by_cases hyq : y.1 = q
      · simp only [f, dif_neg hxq, dif_pos hyq]
        exact ⟨hxi, u, hx, hdom u (hyq ▸ hy)⟩
      · simp only [f, dif_neg hxq, dif_neg hyq]
        exact ⟨hne, u, hx, hy⟩
  intro x y z hxy hyz hxz
  exact hTF (f x) (f y) (f z) (hf x y hxy) (hf y z hyz) (hf x z hxz)

/-- **Lemma 4.1(1) (`\label{lem:leaf}`).** -/
theorem lemma_leaf_part1 (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqC : q ∉ C)
    (hTF : IsTriangleFree (compatGraph K C))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1)
    (hStrict : StrictnessHypotheses K (insert q C) μ)
    {i : Fin d → ℝ} (hi : i ∈ C)
    (hdom : ∀ v : Fin d → ℝ, Illuminates K v q → Illuminates K v i) :
    (minLights K ((insert q C : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) : ℝ) <
      translateEnvelope μ ((insert q C : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
  let Z := insert q C
  let A := Z.erase i
  have hZ : (Z : Set (Fin d → ℝ)) ⊆ frontier K := insert_boundary hC hq
  have hA : (A : Set (Fin d → ℝ)) ⊆ frontier K := by
    intro x hx
    exact hZ (Finset.mem_erase.mp hx).2
  have hiZ : i ∈ Z := Finset.mem_insert_of_mem hi
  have hqi : q ≠ i := fun h => hqC (h.symm ▸ hi)
  have hqA : q ∈ A := Finset.mem_erase.mpr ⟨hqi, Finset.mem_insert_self _ _⟩
  have hm : minLights K (Z : Set (Fin d → ℝ)) ≤
      minLights K (A : Set (Fin d → ℝ)) := by
    obtain ⟨U, hU, hcov⟩ := attained_cover hd hK hA
    rw [← hU]
    apply cover_upper
    intro x hx
    by_cases hxi : x = i
    · subst x
      obtain ⟨v, hv, hvq⟩ := hcov q hqA
      exact ⟨v, hv, hdom v hvq⟩
    · exact hcov x (Finset.mem_erase.mpr ⟨hxi, hx⟩)
  have htfA : IsTriangleFree (compatGraph K A) :=
    dominated_delete_triangle_free hi hTF hdom
  have hweak := (corollary_1_3_proof hd hK hA htfA μ hμ).1
  have hconv_i : i ∉ convexHull ℝ ((Z.erase i : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    convert hStrict.1 i hiZ using 2
    ext x; simp [Z, Finset.mem_erase]
  have hexp := lemma_finite_exposure hd hK hZ hiZ hconv_i μ hμ hStrict.2.2
  exact lt_of_le_of_lt ((Nat.cast_le.mpr hm).trans hweak) hexp

section Matching

variable {V W : Type*}

private theorem perfect_mates {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsPerfectGraphMatching G M) :
    ∃ f : V → V, Function.Involutive f ∧
      (∀ x, G.Adj x (f x)) ∧ ∀ x, s(x, f x) ∈ M := by
  have hex (x : V) : ∃ y, s(x, y) ∈ M := by
    obtain ⟨e, he, hx⟩ := hM.2 x
    revert he hx
    refine Sym2.inductionOn e ?_
    intro a b he hx
    rcases Sym2.mem_iff.mp hx with h | h
    · subst a
      exact ⟨b, he⟩
    · subst b
      exact ⟨a, by rw [Sym2.eq_swap]; exact he⟩
  choose f hf using hex
  have hadj (x : V) : G.Adj x (f x) := hM.1.1 _ (hf x)
  refine ⟨f, ?_, hadj, hf⟩
  intro x
  have heq : s(f x, f (f x)) = s(x, f x) := by
    by_contra hne
    exact hM.1.2 _ (hf (f x)) _ (hf x) hne (f x) (by simp) (by simp)
  have hmem : f (f x) ∈ s(x, f x) := by
    rw [← heq]
    simp
  rcases Sym2.mem_iff.mp hmem with h | h
  · exact h
  · exact False.elim ((hadj (f x)).ne h.symm)

private theorem perfect_of_mates [Fintype V] {G : SimpleGraph V}
    (f : V → V) (hf : Function.Involutive f)
    (hadj : ∀ x, G.Adj x (f x)) :
    HasPerfectMatching G := by
  let M := Finset.univ.image (fun x => s(x, f x))
  have hpair (x v : V) (hv : v ∈ s(x, f x)) :
      s(x, f x) = s(v, f v) := by
    rcases Sym2.mem_iff.mp hv with h | h
    · subst v
      rfl
    · subst v
      rw [hf x, Sym2.eq_swap]
  refine ⟨M, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    exact hadj x
  · intro e he e' he' hne v hv hv'
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he'
    exact hne ((hpair x v hv).trans (hpair y v hv').symm)
  · intro x
    exact ⟨s(x, f x), Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, by simp⟩

private theorem split_mates [Fintype V] (f : V → V)
    (hf : Function.Involutive f) (hne : ∀ x, x ≠ f x) :
    ∃ A : Finset V, A.card + A.card = Fintype.card V ∧
      ∀ x, x ∈ A ∨ f x ∈ A := by
  let e := Fintype.equivFin V
  let A := Finset.univ.filter (fun x => e x < e (f x))
  have hcover (x : V) : x ∈ A ∨ f x ∈ A := by
    rcases lt_or_gt_of_ne (show e x ≠ e (f x) from
        fun h => hne x (e.injective h)) with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hf]; exact h⟩)
  have hdisj : Disjoint A (A.image f) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    rw [hf] at h1
    exact (lt_asymm h1 h2)
  have hall : A ∪ A.image f = Finset.univ := by
    ext x
    constructor
    · intro _
      exact Finset.mem_univ _
    · intro _
      rcases hcover x with hx | hx
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f x, hx, hf x⟩)
  refine ⟨A, ?_, hcover⟩
  calc
    A.card + A.card = A.card + (A.image f).card := by
      rw [Finset.card_image_of_injective _ hf.injective]
    _ = (A ∪ A.image f).card := (Finset.card_union_of_disjoint hdisj).symm
    _ = Fintype.card V := by rw [hall, Finset.card_univ]

private theorem even_perfect [Fintype V] {G : SimpleGraph V}
    (h : HasPerfectMatching G) : Even (Fintype.card V) := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨f, hf, hadj, _⟩ := perfect_mates hM
  obtain ⟨A, hA, _⟩ := split_mates f hf (fun x => (hadj x).ne)
  exact ⟨A.card, hA.symm⟩

private theorem perfect_restrict [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hPM : HasPerfectMatching G)
    (e : W → V) (he : Function.Injective e)
    (hadj : ∀ x y, G.Adj (e x) (e y) → H.Adj x y)
    (hclosed : ∀ x y, G.Adj (e x) y → ∃ z, e z = y) :
    HasPerfectMatching H := by
  obtain ⟨M, hM⟩ := hPM
  obtain ⟨f, hf, hfa, _⟩ := perfect_mates hM
  choose g hg using fun x => hclosed x (f (e x)) (hfa (e x))
  apply perfect_of_mates g
  · intro x
    apply he
    rw [hg, hg, hf]
  · intro x
    apply hadj
    rw [hg]
    exact hfa _

private theorem perfect_restrict_pair [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hPM : HasPerfectMatching G)
    (e : W → V) (he : Function.Injective e)
    (hadj : ∀ x y, G.Adj (e x) (e y) → H.Adj x y)
    (a i : V) (huniq : ∀ y, G.Adj a y → y = i)
    (hrange : ∀ y, (∃ x, e x = y) ↔ y ≠ a ∧ y ≠ i) :
    HasPerfectMatching H := by
  obtain ⟨M, hM⟩ := hPM
  obtain ⟨f, hf, hfa, _⟩ := perfect_mates hM
  have hfi : f a = i := huniq _ (hfa a)
  have hif : f i = a := by rw [← hfi, hf]
  have hex (x : W) : ∃ y, e y = f (e x) := by
    apply (hrange _).mpr
    obtain ⟨hxa, hxi⟩ := (hrange _).mp ⟨x, rfl⟩
    constructor
    · intro h
      exact hxi (by rw [← hf (e x), h, hfi])
    · intro h
      exact hxa (by rw [← hf (e x), h, hif])
  choose g hg using hex
  apply perfect_of_mates g
  · intro x
    apply he
    rw [hg, hg, hf]
  · intro x
    apply hadj
    rw [hg]
    exact hfa _

end Matching

private theorem perfect_cover_bound {K : Set (Fin d → ℝ)}
    {A : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hPM : HasPerfectMatching (unblockedGraph K {q} A)) :
    minLights K (A : Set (Fin d → ℝ)) ≤ A.card / 2 := by
  obtain ⟨M, hM⟩ := hPM
  obtain ⟨f, hf, hadj, _⟩ := perfect_mates hM
  obtain ⟨T, hT, hcover⟩ := split_mates f hf (fun x => (hadj x).ne)
  have hT' : T.card + T.card = A.card := by simpa using hT
  have hex (x : A) :
      ∃ u, Illuminates K u x.1 ∧ Illuminates K u (f x).1 := (hadj x).1.2
  choose u hu hv using hex
  have hcov : IlluminatesSet K (T.image u) (A : Set (Fin d → ℝ)) := by
    intro x hx
    let y : A := ⟨x, hx⟩
    rcases hcover y with hy | hy
    · exact ⟨u y, Finset.mem_image_of_mem u hy, hu y⟩
    · refine ⟨u (f y), Finset.mem_image_of_mem u hy, ?_⟩
      have h := hv (f y)
      rw [hf] at h
      exact h
  exact (cover_upper hcov).trans
    (Finset.card_image_le.trans (by omega))

private theorem add_light_bound (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {A : Finset (Fin d → ℝ)} (hA : (A : Set (Fin d → ℝ)) ⊆ frontier K)
    {B : Finset (Fin d → ℝ)} {u : Fin d → ℝ}
    (hadd : ∀ x ∈ B, x ∉ A → Illuminates K u x) :
    minLights K (B : Set (Fin d → ℝ)) ≤
      minLights K (A : Set (Fin d → ℝ)) + 1 := by
  obtain ⟨U, hU, hcov⟩ := attained_cover hd hK hA
  have hcov' : IlluminatesSet K (insert u U) (B : Set (Fin d → ℝ)) := by
    intro x hx
    by_cases h : x ∈ A
    · obtain ⟨v, hv, hvx⟩ := hcov x h
      exact ⟨v, Finset.mem_insert_of_mem hv, hvx⟩
    · exact ⟨u, Finset.mem_insert_self _ _, hadd x hx h⟩
  have hc := Finset.card_insert_le u U
  rw [hU] at hc
  exact (cover_upper hcov').trans hc

private theorem incompatible_envelope_gain (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {A : Finset (Fin d → ℝ)} (hA : (A : Set (Fin d → ℝ)) ⊆ frontier K)
    {a : Fin d → ℝ} (ha : a ∈ frontier K) (hna : a ∉ A)
    (hinc : ∀ x ∈ A, ¬ AreCompatible K a x)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1) :
    translateEnvelope μ (A : Set (Fin d → ℝ)) + 1 ≤
      translateEnvelope μ ((insert a A : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
  have ha' : (({a} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K := by
    simpa using ha
  have hdis : Disjoint A ({a} : Finset (Fin d → ℝ)) := by
    simp [hna]
  have hfin (F : Finset (Fin d → ℝ)) (hF : (F : Set (Fin d → ℝ)) ⊆ interior K) :
      ∑ _t ∈ F, (1 : ℝ) ≤
        (((F + {a}).filter
          (fun x => x ∉ interior K + (A : Set (Fin d → ℝ)))).card : ℝ) := by
    have hinj : Set.InjOn (fun t : Fin d → ℝ => t + a) (F : Set (Fin d → ℝ)) := by
      intro t _ s _ h
      exact add_right_cancel h
    have hmaps : Set.MapsTo (fun t : Fin d → ℝ => t + a)
        (F : Set (Fin d → ℝ))
        (((F + {a}).filter
          (fun x => x ∉ interior K + (A : Set (Fin d → ℝ)))) : Set (Fin d → ℝ)) := by
      intro t ht
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_add.mpr ⟨t, ht, a, Finset.mem_singleton_self _, rfl⟩
      · rintro ⟨s, hs, x, hx, heq⟩
        have hax : a ≠ x := fun h => hna (h.symm ▸ hx)
        apply hinc x hx
        apply (areCompatible_iff_inter_interior_nonempty hK ha (hA hx) hax).mpr
        exact ⟨t + a, ⟨t, hF ht, a, Set.mem_singleton _, rfl⟩,
          ⟨s, hs, x, Set.mem_singleton _, heq⟩⟩
    have hc := Finset.card_le_card_of_injOn (fun t : Fin d → ℝ => t + a) hmaps hinj
    simpa using (Nat.cast_le (α := ℝ) |>.mpr hc)
  have hred := (lemma_finite_reduction hd hK hA ha' hdis μ hμ
    (fun _ => (1 : ℝ)) measurable_const
    ((Set.finite_singleton (1 : ℝ)).subset (by rintro _ ⟨_, rfl⟩; rfl)) hfin).2
  have hint : (∫ _t in interior K, (1 : ℝ) ∂μ) = 1 := by
    simp [Measure.real, hμ]
  have hunion : A ∪ {a} = insert a A := by
    ext x
    simp [or_comm]
  rw [hint, hunion] at hred
  linarith

section OddComponents

variable {V W : Type*}

private theorem sum_fiber_cards {α β : Type*} [Fintype β]
    (s : Finset α) (f : α → β) :
    (∑ b : β, (s.filter (fun x => f x = b)).card) = s.card := by
  calc
    _ = ∑ b : β, ∑ x ∈ s, if f x = b then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.sum_filter]
      simp
    _ = _ := by rw [Finset.sum_comm]; simp

private theorem mod_sum_le_sum_mod {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) % 2 ≤ ∑ x ∈ s, f x % 2 := by
  have heq : (∑ x ∈ s, f x) =
      (∑ x ∈ s, f x % 2) + 2 * (∑ x ∈ s, f x / 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    omega
  omega

private theorem sum_parity_refinement {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β) (g : β → γ) :
    (∑ c : γ, (Finset.univ.filter (fun x => g (f x) = c)).card % 2) ≤
      ∑ b : β, (Finset.univ.filter (fun x => f x = b)).card % 2 := by
  let n := fun b => (Finset.univ.filter (fun x => f x = b)).card
  have hcount (c : γ) :
      (Finset.univ.filter (fun x => g (f x) = c)).card =
        ∑ b : β, if g b = c then n b else 0 := by
    rw [← sum_fiber_cards (Finset.univ.filter (fun x => g (f x) = c)) f]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : g b = c
    · rw [if_pos h]
      unfold n
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx => hx.2, fun hx => ⟨by rw [hx, h], hx⟩⟩
    · rw [if_neg h]
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx, hxb⟩ := Finset.mem_filter.mp hx
      exact h (hxb ▸ (Finset.mem_filter.mp hx).2)
  calc
    _ ≤ ∑ c : γ, ∑ b : β, if g b = c then n b % 2 else 0 := by
      apply Finset.sum_le_sum
      intro c _
      rw [hcount]
      refine (mod_sum_le_sum_mod Finset.univ (fun b => if g b = c then n b else 0)).trans ?_
      apply Finset.sum_le_sum
      intro b _
      by_cases h : g b = c <;> simp [h]
    _ = _ := by rw [Finset.sum_comm]; simp [n]

private noncomputable def ccFintype [Fintype V] (G : SimpleGraph V) :
    Fintype G.ConnectedComponent :=
  Fintype.ofSurjective G.connectedComponentMk
    (fun c => Quot.inductionOn c (fun x => ⟨x, rfl⟩))

private theorem odd_count_sum [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    oddComponentsCount G =
      ∑ c : G.ConnectedComponent,
        (Finset.univ.filter (fun x => G.connectedComponentMk x = c)).card % 2 := by
  have hcard (c : G.ConnectedComponent) :
      c.supp.ncard =
        (Finset.univ.filter (fun x => G.connectedComponentMk x = c)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext x; simp
  unfold oddComponentsCount
  have hodd_card : {c : G.ConnectedComponent | Odd c.supp.ncard}.ncard =
      (Finset.univ.filter (fun c : G.ConnectedComponent => Odd c.supp.ncard)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext c; simp
  rw [hodd_card]
  have hone (s : Finset G.ConnectedComponent) :
      s.card = ∑ _c ∈ s, (1 : ℕ) := by simp
  rw [hone, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  rw [hcard]
  split_ifs with h
  · rw [Nat.odd_iff] at h; omega
  · rw [Nat.odd_iff] at h; omega

private theorem cc_adj {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    G.connectedComponentMk x = G.connectedComponentMk y :=
  Quot.sound h.reachable

private theorem odd_count_delete [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (f : W → V) (hf : Function.Injective f)
    (ha : ∀ x y, H.Adj x y → G.Adj (f x) (f y))
    (hmiss : ∀ x y, x ∉ Set.range f → y ∉ Set.range f → x ≠ y → G.Adj x y)
    (n : ℕ) (hsize : Fintype.card V + n = Fintype.card W + 2) :
    oddComponentsCount G ≤ oddComponentsCount H + n := by
  letI : Fintype G.ConnectedComponent := ccFintype G
  letI : Fintype H.ConnectedComponent := ccFintype H
  let p := G.connectedComponentMk
  let r := H.connectedComponentMk
  have hrel : ∀ x y, H.Reachable x y → p (f x) = p (f y) := by
    intro x y h
    obtain ⟨w⟩ := h
    induction w with
    | nil => rfl
    | cons h _ ih => exact (cc_adj (ha _ _ h)).trans ih
  let g : H.ConnectedComponent → G.ConnectedComponent :=
    Quot.lift (fun x => p (f x)) hrel
  let D := (Finset.univ : Finset V) \ Finset.univ.image f
  have hD (x : V) : x ∈ D ↔ x ∉ Set.range f := by
    simp [D, Set.mem_range]
  have hDc : D.card + n = 2 := by
    have hc := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (Finset.univ.image f))
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Finset.card_univ] at hc
    change D.card + Fintype.card W = Fintype.card V at hc
    omega
  have hsame (x y : V) (hx : x ∈ D) (hy : y ∈ D) : p x = p y := by
    by_cases h : x = y
    · rw [h]
    · exact cc_adj (hmiss x y ((hD x).mp hx) ((hD y).mp hy) h)
  have hrem :
      (∑ c : G.ConnectedComponent, (D.filter (fun x => p x = c)).card % 2) ≤ n := by
    by_cases h : D.Nonempty
    · obtain ⟨x, hx⟩ := h
      rw [Finset.sum_eq_single (p x)]
      · have hfull : D.filter (fun y => p y = p x) = D :=
          Finset.filter_eq_self.mpr (fun y hy => hsame y x hy hx)
        rw [hfull]
        omega
      · intro c _ hne
        have hempty : D.filter (fun y => p y = c) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro y hy
          obtain ⟨hy, heq⟩ := Finset.mem_filter.mp hy
          exact hne (heq.symm.trans (hsame y x hy hx))
        simp [hempty]
      · intro hbad
        exact False.elim (hbad (Finset.mem_univ _))
    · have he : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      simp [he]
  have hpart (c : G.ConnectedComponent) :
      (Finset.univ.filter (fun x => p x = c)).card =
        (Finset.univ.filter (fun x => g (r x) = c)).card +
          (D.filter (fun x => p x = c)).card := by
    let S := Finset.univ.filter (fun x => g (r x) = c)
    have heq : Finset.univ.filter (fun x => p x = c) =
        S.image f ∪ D.filter (fun x => p x = c) := by
      ext x
      constructor
      · intro hx
        have hxc := (Finset.mem_filter.mp hx).2
        by_cases h : x ∈ Set.range f
        · obtain ⟨y, rfl⟩ := h
          exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hxc⟩, rfl⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨(hD x).mpr h, hxc⟩)
      · intro hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp hy).2
        · exact (Finset.mem_filter.mp hx).2
    have hdis : Disjoint (S.image f) (D.filter (fun x => p x = c)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact ((hD _).mp (Finset.mem_filter.mp hx').1) ⟨y, rfl⟩
    rw [heq, Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hf]
  rw [odd_count_sum G, odd_count_sum H]
  calc
    _ ≤ ∑ c : G.ConnectedComponent,
        ((Finset.univ.filter (fun x => g (r x) = c)).card % 2 +
          (D.filter (fun x => p x = c)).card % 2) := by
      apply Finset.sum_le_sum
      intro c _
      have h := hpart c
      change (Finset.univ.filter (fun x => p x = c)).card % 2 ≤ _
      omega
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add (sum_parity_refinement r g) hrem

private theorem card_compl_finset [Fintype V] (S : Finset V) :
    Fintype.card {x : V // x ∉ S} + S.card = Fintype.card V := by
  rw [Fintype.card_subtype]
  have he : Finset.univ.filter (fun x => x ∉ S) = Finset.univ \ S := by
    ext x
    simp
  rw [he]
  simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)

private theorem odd_count_restrict_barrier [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (e : W → V) (he : Function.Injective e)
    (ha : ∀ x y, H.Adj x y → G.Adj (e x) (e y))
    (hmiss : ∀ x y, x ∉ Set.range e → y ∉ Set.range e → x ≠ y → G.Adj x y)
    (hsize : Fintype.card V = Fintype.card W + 2)
    (S : Finset V) (T : Finset W)
    (hT : ∀ x, x ∈ T ↔ e x ∈ S)
    (hS : S.card ≤ oddComponentsCount (G.induce {x : V | x ∉ S})) :
    T.card ≤ oddComponentsCount (H.induce {x : W | x ∉ T}) := by
  have hle : T.card ≤ S.card := by
    calc
      _ = (T.image e).card := (Finset.card_image_of_injective _ he).symm
      _ ≤ _ := Finset.card_le_card (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact (hT y).mp hy)
  let f : {x : W // x ∉ T} → {x : V // x ∉ S} :=
    fun x => ⟨e x.1, fun h => x.2 ((hT _).mpr h)⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (he (congrArg Subtype.val h))
  have hfr (x : {x : V // x ∉ S}) (hx : x ∉ Set.range f) :
      x.1 ∉ Set.range e := by
    rintro ⟨y, hy⟩
    have hyT : y ∉ T := fun h => x.2 (hy ▸ (hT y).mp h)
    exact hx ⟨⟨y, hyT⟩, Subtype.ext hy⟩
  have hsz : Fintype.card {x : V // x ∉ S} + (S.card - T.card) =
      Fintype.card {x : W // x ∉ T} + 2 := by
    have hv := card_compl_finset S
    have hw := card_compl_finset T
    omega
  have hbound := odd_count_delete (G.induce {x : V | x ∉ S})
    (H.induce {x : W | x ∉ T}) f hf
    (fun x y h => ha x.1 y.1 h)
    (fun x y hx hy hne => hmiss x.1 y.1 (hfr x hx) (hfr y hy)
      (fun h => hne (Subtype.ext h))) (S.card - T.card) hsz
  omega

end OddComponents

set_option maxHeartbeats 800000 in
private lemma oddComponentsCount_induce_congr {V : Type*} {G : SimpleGraph V} {s t : Set V}
    (h : s = t) : oddComponentsCount (G.induce s) = oddComponentsCount (G.induce t) := by
  subst h; rfl

private theorem sparse_delete_edge
    {K : Set (Fin d → ℝ)} {q a i : Fin d → ℝ}
    {J : Finset (Fin d → ℝ)} {useLJ : Bool} {B X : Finset J}
    (ha : a ∈ J) (hi : i ∈ J) (hai : a ≠ i)
    (hcomp : AreCompatible K a i) (hblk : a + i - q ∉ K)
    (hs : IsSparseBarrier K q J useLJ B X) :
    let J' := (J.erase a).erase i
    ∃ B' X' : Finset J', IsSparseBarrier K q J' useLJ B' X' := by
  let J' := (J.erase a).erase i
  let e : J' → J := fun x =>
    ⟨x.1, (Finset.mem_erase.mp (Finset.mem_erase.mp x.2).2).2⟩
  have he : Function.Injective e := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : J => z.1) h)
  let pull := fun S : Finset J => Finset.univ.filter (fun x : J' => e x ∈ S)
  have hp (S : Finset J) (x : J') : x ∈ pull S ↔ e x ∈ S := by
    simp [pull]
  have hsize : Fintype.card J = Fintype.card J' + 2 := by
    have hi' : i ∈ J.erase a := Finset.mem_erase.mpr ⟨hai.symm, hi⟩
    have h1 := Finset.card_erase_add_one ha
    have h2 := Finset.card_erase_add_one hi'
    simp only [Fintype.card_coe, J']
    omega
  let G := if useLJ then supportedUnblockedGraph K q J else unblockedGraph K {q} J
  let H := if useLJ then supportedUnblockedGraph K q J' else unblockedGraph K {q} J'
  have hadj : ∀ x y, H.Adj x y → G.Adj (e x) (e y) := by
    intro x y
    cases useLJ <;> exact fun h => h
  have hmissing (x : J) (hx : x ∉ Set.range e) : x.1 = a ∨ x.1 = i := by
    by_cases hxa : x.1 = a
    · exact Or.inl hxa
    · by_cases hxi : x.1 = i
      · exact Or.inr hxi
      · exact False.elim (hx ⟨⟨x.1, Finset.mem_erase.mpr
          ⟨hxi, Finset.mem_erase.mpr ⟨hxa, x.2⟩⟩⟩, rfl⟩)
  have hedge : G.Adj ⟨a, ha⟩ ⟨i, hi⟩ := by
    cases useLJ
    · exact ⟨hcomp, fun z hz => by
        have hzq := Finset.mem_singleton.mp hz
        subst z
        exact hblk⟩
    · exact Or.inl ⟨hcomp, hblk⟩
  have hmiss : ∀ x y, x ∉ Set.range e → y ∉ Set.range e → x ≠ y → G.Adj x y := by
    intro x y hx hy hne
    rcases hmissing x hx with hxa | hxi <;>
      rcases hmissing y hy with hya | hyi
    · exact False.elim (hne (Subtype.ext (hxa.trans hya.symm)))
    · have hx' : x = ⟨a, ha⟩ := Subtype.ext hxa
      have hy' : y = ⟨i, hi⟩ := Subtype.ext hyi
      rw [hx', hy']
      exact hedge
    · have hx' : x = ⟨i, hi⟩ := Subtype.ext hxi
      have hy' : y = ⟨a, ha⟩ := Subtype.ext hya
      rw [hx', hy']
      exact hedge.symm
    · exact False.elim (hne (Subtype.ext (hxi.trans hyi.symm)))
  obtain ⟨hdis, hbar, hav, hmeet⟩ := hs
  refine ⟨pull B, pull X, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hy
    exact Finset.disjoint_left.mp hdis ((hp B x).mp hx) ((hp X x).mp hy)
  · intro u v huv
    obtain ⟨D, hDX, hD⟩ := hbar (e u) (e v) huv
    refine ⟨pull D, ?_, ?_⟩
    · intro x hx
      exact (hp X x).mpr (hDX ((hp D x).mp hx))
    · have hD' : (B ∪ {e u, e v} ∪ D).card ≤
          oddComponentsCount (G.induce {x : J | x ∉ B ∪ {e u, e v} ∪ D}) := by
        dsimp only at hD
        convert hD using 1
        · congr 1; ext x; simp [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        · exact oddComponentsCount_induce_congr (by ext x; simp [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton])
      have hres := odd_count_restrict_barrier G H e he hadj hmiss hsize
        (B ∪ {e u, e v} ∪ D) (pull B ∪ {u, v} ∪ pull D)
        (by
          intro x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hp,
            he.eq_iff])
        hD'
      dsimp only
      convert hres using 1
      · congr 1; ext x; simp [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      · exact oddComponentsCount_induce_congr (by
          ext x; change x ∉ _ ↔ x ∉ _
          simp [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton])
  · intro k f hf havoid
    let g : Fin k → J := fun r => e (f r)
    have hg : IsOddCycleMap (unblockedGraph K {q} J) k g :=
      ⟨hf.1, hf.2.1, he.comp hf.2.2.1, fun r => hf.2.2.2 r⟩
    have hga : ∀ r, g r ∉ B := fun r h => havoid r ((hp B _).mpr h)
    convert hav k g hg hga using 2
    ext r; simp [hp, g]
  · intro k f hf hsome
    let g : Fin k → J := fun r => e (f r)
    have hg : IsOddCycleMap (unblockedGraph K {q} J) k g :=
      ⟨hf.1, hf.2.1, he.comp hf.2.2.1, fun r => hf.2.2.2 r⟩
    obtain ⟨r, hr⟩ := hsome
    have hgb : ∃ r, g r ∈ B := ⟨r, (hp B _).mp hr⟩
    convert hmeet k g hg hgb using 2
    ext r; simp [sparseKeptCycleEdge, hp, g]

set_option maxHeartbeats 800000 in
/-- **Lemma 4.1(2) (`\label{lem:leaf}`).** -/
theorem lemma_leaf_part2 (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqC : q ∉ C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hPM : HasPerfectMatching (unblockedGraph K {q} C))
    (hm : minLights K ((insert q C : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) = C.card / 2 + 1)
    {a i : Fin d → ℝ} (ha : a ∈ C) (hi : i ∈ C) (hai : a ≠ i)
    (hdom : ∀ v : Fin d → ℝ, Illuminates K v a → Illuminates K v i) :
    let R' : Finset (Fin d → ℝ) := (C.erase a).erase i
    (∀ w ∈ C, AreCompatible K a w → w = i) ∧
    AreCompatible K a i ∧ a + i - q ∉ K ∧
    (∀ M, IsPerfectGraphMatching (compatGraph K C) M →
      s((⟨a, ha⟩ : C), (⟨i, hi⟩ : C)) ∈ M) ∧
    HasPerfectMatching (unblockedGraph K {q} R') ∧
    minLights K ((insert q R' : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) = R'.card / 2 + 1 ∧
    (∀ (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ], μ (interior K) = 1 →
      StrictnessHypotheses K (insert q C) μ →
      translateEnvelope μ ((insert q R' : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) + 1 <
        translateEnvelope μ ((insert q C : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) ∧
    (∀ (J : Finset (Fin d → ℝ)) (useLJ : Bool) (B X : Finset J),
      J ⊆ C → a ∈ J → i ∈ J →
      IsSparseBarrier K q J useLJ B X →
      let J' := (J.erase a).erase i
      ∃ B' X' : Finset J', IsSparseBarrier K q J' useLJ B' X') := by
  let R := (C.erase a).erase i
  let A := insert q R
  let Z := insert q C
  have hRC : R ⊆ C := by
    intro x hx
    exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
  have hR : (R : Set (Fin d → ℝ)) ⊆ frontier K :=
    fun _ hx => hC (hRC hx)
  have hA : (A : Set (Fin d → ℝ)) ⊆ frontier K := insert_boundary hR hq
  have hZ : (Z : Set (Fin d → ℝ)) ⊆ frontier K := insert_boundary hC hq
  have hqa : q ≠ a := fun h => hqC (h.symm ▸ ha)
  have hqi : q ≠ i := fun h => hqC (h.symm ▸ hi)
  have hi' : i ∈ C.erase a := Finset.mem_erase.mpr ⟨hai.symm, hi⟩
  have hcard : C.card = R.card + 2 := by
    have h1 := Finset.card_erase_add_one ha
    have h2 := Finset.card_erase_add_one hi'
    unfold R
    omega
  obtain ⟨u, hua⟩ := boundary_light hK (hC ha)
  have hui := hdom u hua
  have hac : AreCompatible K a i := ⟨hai, u, hua, hui⟩
  have huniq : ∀ w ∈ C, AreCompatible K a w → w = i := by
    intro w hw haw
    by_contra hwi
    obtain ⟨v, hva, hvw⟩ := haw.2
    have hiw : AreCompatible K i w := ⟨Ne.symm hwi, v, hdom v hva, hvw⟩
    exact hTF ⟨a, ha⟩ ⟨i, hi⟩ ⟨w, hw⟩ hac hiw haw
  have hforce : ∀ M, IsPerfectGraphMatching (compatGraph K C) M →
      s((⟨a, ha⟩ : C), (⟨i, hi⟩ : C)) ∈ M := by
    intro M hM
    obtain ⟨f, _, hf, hmem⟩ := perfect_mates hM
    have heq : f ⟨a, ha⟩ = ⟨i, hi⟩ :=
      Subtype.ext (huniq _ (f ⟨a, ha⟩).2 (hf ⟨a, ha⟩))
    exact heq ▸ hmem ⟨a, ha⟩
  let e : R → C := fun x => ⟨x.1, hRC x.2⟩
  have he : Function.Injective e := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : C => z.1) h)
  have hrange (y : C) :
      (∃ x, e x = y) ↔ y ≠ ⟨a, ha⟩ ∧ y ≠ ⟨i, hi⟩ := by
    constructor
    · rintro ⟨x, rfl⟩
      have h1 := Finset.mem_erase.mp x.2
      exact ⟨fun h => (Finset.mem_erase.mp h1.2).1 (congrArg Subtype.val h),
        fun h => h1.1 (congrArg Subtype.val h)⟩
    · rintro ⟨hya, hyi⟩
      have hya' : y.1 ≠ a := fun h => hya (Subtype.ext h)
      have hyi' : y.1 ≠ i := fun h => hyi (Subtype.ext h)
      exact ⟨⟨y.1, Finset.mem_erase.mpr
        ⟨hyi', Finset.mem_erase.mpr ⟨hya', y.2⟩⟩⟩, rfl⟩
  have hPMR : HasPerfectMatching (unblockedGraph K {q} R) :=
    perfect_restrict_pair hPM e he (fun _ _ h => h) ⟨a, ha⟩ ⟨i, hi⟩
      (fun y h => Subtype.ext (huniq _ y.2 h.1)) hrange
  have hmc := perfect_cover_bound hPMR
  have hrem (x : Fin d → ℝ) (hx : x ∈ C) (hxr : x ∉ R) :
      x = a ∨ x = i := by
    by_cases hxa : x = a
    · exact Or.inl hxa
    · by_cases hxi : x = i
      · exact Or.inr hxi
      · exact False.elim (hxr
          (Finset.mem_erase.mpr ⟨hxi, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩))
  have hqaInc : ¬ AreCompatible K q a := by
    rintro ⟨_, v, hvq, hva⟩
    have hsmall := add_light_bound hd hK hR (B := Z) (u := v) (by
      intro x hx hxr
      rcases Finset.mem_insert.mp hx with h | hx
      · subst x
        exact hvq
      · rcases hrem x hx hxr with h | h
        · subst x
          exact hva
        · subst x
          exact hdom v hva)
    change minLights K (Z : Set (Fin d → ℝ)) = C.card / 2 + 1 at hm
    omega
  have hblk : a + i - q ∉ K := by
    intro h
    exact hqaInc (lemma_midpoint_blocker hd hK (hC ha) (hC hi)
      hq hqa hqi hac h).1
  have hmR : minLights K (A : Set (Fin d → ℝ)) = R.card / 2 + 1 := by
    obtain ⟨v, hv⟩ := boundary_light hK hq
    have hu := add_light_bound hd hK hR (B := A) (u := v) (by
      intro x hx hxr
      have heq := (Finset.mem_insert.mp hx).resolve_right hxr
      subst x
      exact hv)
    have hl := add_light_bound hd hK hA (B := Z) (u := u) (by
      intro x hx hxA
      have hxq : x ≠ q := fun h => hxA (Finset.mem_insert.mpr (Or.inl h))
      have hxR : x ∉ R := fun h => hxA (Finset.mem_insert_of_mem h)
      have hxC := (Finset.mem_insert.mp hx).resolve_left hxq
      rcases hrem x hxC hxR with h | h
      · subst x
        exact hua
      · subst x
        exact hui)
    change minLights K (Z : Set (Fin d → ℝ)) = C.card / 2 + 1 at hm
    omega
  refine ⟨huniq, hac, hblk, hforce, hPMR, hmR, ?_, ?_⟩
  · intro μ hprob hμ hStrict
    have hna : a ∉ A := by
      simp [A, R, hqa.symm]
    have hinc : ∀ x ∈ A, ¬ AreCompatible K a x := by
      intro x hx hax
      rcases Finset.mem_insert.mp hx with h | hx
      · subst x
        exact hqaInc (compat_symm hax)
      · exact (Finset.mem_erase.mp hx).1 (huniq x (hRC hx) hax)
    have hg := incompatible_envelope_gain hd hK hA (hC ha) hna hinc μ hμ
    have heq : insert a A = Z.erase i := by
      ext x
      simp only [A, Z, R, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (h | h | ⟨hxi, _, hx⟩)
        · subst x
          exact ⟨hai, Or.inr ha⟩
        · subst x
          exact ⟨hqi, Or.inl rfl⟩
        · exact ⟨hxi, Or.inr hx⟩
      · rintro ⟨hxi, hq' | hx⟩
        · exact Or.inr (Or.inl hq')
        · by_cases h : x = a
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨hxi, h, hx⟩)
    rw [heq] at hg
    have hiZ : i ∈ Z := Finset.mem_insert_of_mem hi
    have hconv_i : i ∉ convexHull ℝ ((Z.erase i : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
      convert hStrict.1 i hiZ using 2
      ext x; simp [Z, Finset.mem_erase]
    exact lt_of_le_of_lt hg
      (lemma_finite_exposure hd hK hZ hiZ hconv_i μ hμ hStrict.2.2)
  · intro J useLJ B X _ haJ hiJ hs
    exact sparse_delete_edge haJ hiJ hai hac hblk hs

section SampleCounting

private theorem active_subset_iff {K : Set (Fin d → ℝ)}
    {C J : Finset (Fin d → ℝ)} {q t i : Fin d → ℝ}
    (hJC : J ⊆ C) (hi : i ∈ J) :
    i ∈ activeSet K {q} J t ↔ i ∈ activeSet K {q} C t := by
  simp only [activeSet, inactiveSet, Finset.mem_sdiff, Finset.mem_filter]
  exact ⟨fun ⟨_, h⟩ => ⟨hJC hi, fun ⟨_, hq⟩ => h ⟨hi, hq⟩⟩,
    fun ⟨_, h⟩ => ⟨hi, fun ⟨_, hq⟩ => h ⟨hJC hi, hq⟩⟩⟩

private theorem outputs_eq_gen {K : Set (Fin d → ℝ)}
    {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hJC : J ⊆ C) (F : Finset (Fin d → ℝ)) :
    activeOutputs K C q J F = activeOutputsGen K {q} J F := by
  ext x
  simp only [activeOutputs, activeOutputsGen, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product]
  constructor
  · rintro ⟨p, ⟨⟨ht, hi⟩, hw⟩, rfl⟩
    exact ⟨p, ⟨⟨ht, hi⟩, (active_subset_iff hJC hi).mpr hw⟩, rfl⟩
  · rintro ⟨p, ⟨⟨ht, hi⟩, hw⟩, rfl⟩
    exact ⟨p, ⟨⟨ht, hi⟩, (active_subset_iff hJC hi).mp hw⟩, rfl⟩

private theorem active_inactive_card (K : Set (Fin d → ℝ))
    (q : Fin d → ℝ) (J : Finset (Fin d → ℝ)) (t : Fin d → ℝ) :
    (activeSet K {q} J t).card + (inactiveSet K {q} J t).card = J.card := by
  have hsub : inactiveSet K {q} J t ⊆ J := fun x hx => by
    simp only [inactiveSet, Finset.mem_filter] at hx; exact hx.1
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have heq : activeSet K {q} J t = J \ inactiveSet K {q} J t := by
    ext x; simp only [activeSet, Finset.mem_sdiff]
  rw [heq]
  exact hcard

private theorem inactive_light {K : Set (Fin d → ℝ)}
    {q t i : Fin d → ℝ} {J : Finset (Fin d → ℝ)}
    (hi : i ∈ inactiveSet K {q} J t) :
    i ∈ J ∧ Illuminates K (t - q) i := by
  obtain ⟨hi, r, hr, hl⟩ := Finset.mem_filter.mp hi
  have hrq := Finset.mem_singleton.mp hr
  subst r
  exact ⟨hi, hl⟩

private theorem inactive_le_two {K : Set (Fin d → ℝ)}
    {J : Finset (Fin d → ℝ)} (hTF : IsTriangleFree (compatGraph K J))
    (q t : Fin d → ℝ) :
    (inactiveSet K {q} J t).card ≤ 2 := by
  let D := inactiveSet K {q} J t
  by_cases hD : D.Nonempty
  · obtain ⟨x, hx⟩ := hD
    by_cases hD' : (D.erase x).Nonempty
    · obtain ⟨y, hy⟩ := hD'
      obtain ⟨hyx, hy⟩ := Finset.mem_erase.mp hy
      have hsub : D ⊆ {x, y} := by
        intro z hz
        by_cases hzx : z = x
        · exact Finset.mem_insert.mpr (Or.inl hzx)
        by_cases hzy : z = y
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hzy))
        obtain ⟨hxJ, hlx⟩ := inactive_light hx
        obtain ⟨hyJ, hly⟩ := inactive_light hy
        obtain ⟨hzJ, hlz⟩ := inactive_light hz
        exact False.elim (hTF ⟨x, hxJ⟩ ⟨y, hyJ⟩ ⟨z, hzJ⟩
          ⟨hyx.symm, t - q, hlx, hly⟩
          ⟨Ne.symm hzy, t - q, hly, hlz⟩
          ⟨Ne.symm hzx, t - q, hlx, hlz⟩)
      exact (Finset.card_le_card hsub).trans (by simp [hyx.symm])
    · have he := Finset.not_nonempty_iff_eq_empty.mp hD'
      have hc := Finset.card_erase_add_one hx
      rw [he, Finset.card_empty] at hc
      change D.card ≤ 2
      omega
  · have he := Finset.not_nonempty_iff_eq_empty.mp hD
    change D.card ≤ 2
    simp [he]

private theorem inactive_supported_pair {K : Set (Fin d → ℝ)}
    {J : Finset (Fin d → ℝ)} {q t x y : Fin d → ℝ}
    (hq : q ∈ frontier K) (ht : t ∈ interior K)
    (hx : x ∈ inactiveSet K {q} J t) (hy : y ∈ inactiveSet K {q} J t)
    (hne : x ≠ y) : IsSupportedPair K q x y := by
  have hqt : q ≠ t := by
    intro h
    subst t
    exact hq.2 ht
  exact ⟨hne, t - q, (inactive_light hx).2, (inactive_light hy).2,
    illuminates_iff_nt.mpr (HadwigerNoTriple.illuminates_sub_of_mem_interior hqt ht)⟩

private noncomputable def selectedArrows (K : Set (Fin d → ℝ))
    (q : Fin d → ℝ) (J F : Finset (Fin d → ℝ)) (B X : Finset J) :
    Finset ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) :=
  (F ×ˢ (J ×ˢ J)).filter fun e =>
    isSelectableArrow K {q} J F e.1 e.2.1 e.2.2 ∧
    (inactiveSet K {q} J e.1).Nonempty ∧
    ∃ (k : ℕ) (f : Fin k → J) (r : Fin k),
      IsOddCycleMap (unblockedGraph K {q} J) k f ∧
      (∀ l, shiftArrow K {q} J F e.1 (f l).1 (f (finSucc l)).1) ∧
      e.2.1 = (f r).1 ∧ e.2.2 = (f (finSucc r)).1 ∧
      sparseKeptCycleEdge B X f r

private theorem selected_selectable {K : Set (Fin d → ℝ)}
    {q : Fin d → ℝ} {J F : Finset (Fin d → ℝ)} {B X : Finset J}
    (e) (he : e ∈ selectedArrows K q J F B X) :
    isSelectableArrow K {q} J F e.1 e.2.1 e.2.2 :=
  (Finset.mem_filter.mp he).2.1

private noncomputable def chargingArrows {K : Set (Fin d → ℝ)}
    {q : Fin d → ℝ} {J F : Finset (Fin d → ℝ)}
    {S : Finset ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ))}
    (ρ : RolesAssignment K {q} J F S) :=
  S.filter (fun e => isTwoVertexPath K {q} J F (ρ.termS e) e.2.2 e.2.1)

private noncomputable def sent {K : Set (Fin d → ℝ)}
    {q : Fin d → ℝ} {J F : Finset (Fin d → ℝ)}
    {S : Finset ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ))}
    (ρ : RolesAssignment K {q} J F S) (t : Fin d → ℝ) :=
  ((chargingArrows ρ).filter (fun e => e.1 = t)).card

private noncomputable def received {K : Set (Fin d → ℝ)}
    {q : Fin d → ℝ} {J F : Finset (Fin d → ℝ)}
    {S : Finset ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ))}
    (ρ : RolesAssignment K {q} J F S) (t : Fin d → ℝ) :=
  ((chargingArrows ρ).filter (fun e => ρ.termS e = t)).card

private noncomputable def uncharged {K : Set (Fin d → ℝ)}
    {q : Fin d → ℝ} {J F : Finset (Fin d → ℝ)}
    {S : Finset ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ))}
    (ρ : RolesAssignment K {q} J F S) (t : Fin d → ℝ) :=
  numDirectedPaths K {q} J F t - received ρ t

private noncomputable def gain {K : Set (Fin d → ℝ)}
    {q : Fin d → ℝ} {J F : Finset (Fin d → ℝ)}
    {S : Finset ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ))}
    (ρ : RolesAssignment K {q} J F S) (t : Fin d → ℝ) :=
  uncharged ρ t + sent ρ t - (inactiveSet K {q} J t).card

private theorem sum_fiber_cards_on {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → β) (h : ∀ x ∈ s, f x ∈ t) :
    (∑ b ∈ t, (s.filter (fun x => f x = b)).card) = s.card := by
  calc
    _ = ∑ b ∈ t, ∑ x ∈ s, if f x = b then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ _x ∈ s, (1 : ℕ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      simp [h x hx]
    _ = _ := by simp

private theorem sent_eq_received {K : Set (Fin d → ℝ)}
    {q : Fin d → ℝ} {J F : Finset (Fin d → ℝ)}
    {S : Finset ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ))}
    (ρ : RolesAssignment K {q} J F S)
    (hS : ∀ e ∈ S, isSelectableArrow K {q} J F e.1 e.2.1 e.2.2) :
    (∑ t ∈ F, sent ρ t) = ∑ t ∈ F, received ρ t := by
  unfold sent received
  have h1 := sum_fiber_cards_on (chargingArrows ρ) F Prod.fst
    (fun e he => (hS e (Finset.mem_filter.mp he).1).1)
  have h2 := sum_fiber_cards_on (chargingArrows ρ) F ρ.termS
    (fun e he => (ρ.term_spec e (Finset.mem_filter.mp he).1).2.1)
  have h1' : (∑ t ∈ F, ((chargingArrows ρ).filter (fun e => e.1 = t)).card) =
      (chargingArrows ρ).card := by
    convert h1 using 2 with t; congr 1; ext e; simp
  have h2' : (∑ t ∈ F, ((chargingArrows ρ).filter (fun e => ρ.termS e = t)).card) =
      (chargingArrows ρ).card := by
    convert h2 using 2 with t; congr 1; ext e; simp
  exact h1'.trans h2'.symm

private theorem received_le_paths {K : Set (Fin d → ℝ)}
    {q : Fin d → ℝ} {J F : Finset (Fin d → ℝ)}
    {S : Finset ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ))}
    (ρ : RolesAssignment K {q} J F S)
    {t : Fin d → ℝ}
    (hout : ∀ j a b, shiftArrow K {q} J F t j a →
      shiftArrow K {q} J F t j b → a = b) :
    received ρ t ≤ numDirectedPaths K {q} J F t := by
  let T := (chargingArrows ρ).filter (fun e => ρ.termS e = t)
  have hspec (e) (he : e ∈ T) :
      e ∈ S ∧ ρ.termS e = t ∧ isTwoVertexPath K {q} J F t e.2.2 e.2.1 := by
    obtain ⟨he, het⟩ := Finset.mem_filter.mp he
    obtain ⟨hes, hp⟩ := Finset.mem_filter.mp he
    exact ⟨hes, het, het ▸ hp⟩
  unfold received numDirectedPaths
  apply Finset.card_le_card_of_injOn (fun e => e.2.2)
  · intro e he
    obtain ⟨_, _, h⟩ := hspec e he
    exact Finset.mem_filter.mpr ⟨h.1.2.1, h.1.2.1, h.2.1⟩
  · intro e he e' he' h
    obtain ⟨hes, het, hp⟩ := hspec e he
    obtain ⟨hes', het', hp'⟩ := hspec e' he'
    have h' : e.2.2 = e'.2.2 := h
    have hhead : e.2.1 = e'.2.1 := by
      apply hout e.2.2
      · exact hp.1
      · rw [h']
        exact hp'.1
    exact ρ.charge_inj e hes e' hes' (by rw [het]; exact hp)
      (by rw [het']; exact hp') (het.trans het'.symm) h' hhead

private theorem local_balance_arithmetic (d0 g0 T L : ℕ)
    (hd0 : d0 ≤ 2)
    (hroles : L ≤ T + 2 * (d0 + g0))
    (hone : d0 = 1 → g0 = 0 → 3 ≤ L)
    (htwo : d0 = 2 → g0 < 2 → 10 ≤ L ∨ (g0 = 1 ∧ 1 ≤ T)) :
    d0 ≤ g0 + T := by
  by_cases h : d0 ≤ g0
  · omega
  by_cases h1 : d0 = 1
  · have h0 : g0 = 0 := by omega
    have := hone h1 h0
    omega
  · have h2 : d0 = 2 := by omega
    rcases htwo h2 (by omega) with hl | ⟨hg, ht⟩ <;> omega

-- =============================================================================
-- Core Digraph Decomposition, Involution Matching, and Role Budget Engine
-- (Shared by `sparse_role_estimates`, `step3_patch_accounting`, and
-- `component_patch_accounting`)
-- =============================================================================

private lemma activeSet_mem_iff {K : Set (Fin d → ℝ)} {Q A : Finset (Fin d → ℝ)} {t x : Fin d → ℝ} :
    x ∈ activeSet K Q A t ↔ x ∈ A ∧ x ∉ inactiveSet K Q A t := by
  simp only [activeSet, Finset.mem_sdiff]

private lemma finSucc_finPred_eq {k : ℕ} (hk : 3 ≤ k) (r : Fin k) :
    finSucc (finPred r) = r := by
  ext
  simp only [finSucc, finPred]
  have hlt := r.2
  by_cases h0 : r.1 = 0
  · rw [h0, Nat.zero_add]
    have h1 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, show k - 1 + 1 = k by omega, Nat.mod_self]
  · have h1 : r.1 + k - 1 = k + (r.1 - 1) := by omega
    have h2 : (r.1 - 1) % k = r.1 - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.add_mod_left, h2, show r.1 - 1 + 1 = r.1 by omega, Nat.mod_eq_of_lt hlt]

private lemma finPred_ne_finSucc_of_ge3 {k : ℕ} (hk : 3 ≤ k) (r : Fin k) :
    finPred r ≠ finSucc r := by
  intro heq
  have h1 : (finPred r).1 = (finSucc r).1 := congrArg Fin.val heq
  simp only [finPred, finSucc] at h1
  have hlt := r.2
  have hmod1 : (r.1 + k - 1) % k = if r.1 = 0 then k - 1 else r.1 - 1 := by
    split_ifs with h0
    · rw [h0]; simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    · have : r.1 + k - 1 = k + (r.1 - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hmod2 : (r.1 + 1) % k = if r.1 + 1 = k then 0 else r.1 + 1 := by
    split_ifs with h0
    · rw [h0, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hmod1, hmod2] at h1
  split_ifs at h1 <;> omega

private lemma finSucc_finSucc_ne_of_ge3 {k : ℕ} (hk : 3 ≤ k) (r : Fin k) :
    finSucc (finSucc r) ≠ r := by
  intro heq
  have h1 : (finSucc (finSucc r)).1 = r.1 := congrArg Fin.val heq
  simp only [finSucc] at h1
  have hlt := r.2
  have hmod : ((r.1 + 1) % k + 1) % k = (r.1 + 2) % k := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hmod] at h1
  have hmod2 : (r.1 + 2) % k = if r.1 + 2 < k then r.1 + 2 else r.1 + 2 - k := by
    split_ifs with h0
    · exact Nat.mod_eq_of_lt h0
    · have hadd : r.1 + 2 = k + (r.1 + 2 - k) := by omega
      have hlt2 : r.1 + 2 - k < k := by omega
      rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]; omega
  rw [hmod2] at h1
  split_ifs at h1 <;> omega

/-- Abstract functional digraph on a finite set `W` (in-degree ≤ 1, out-degree ≤ 1, loopless). -/
private structure FuncDigraph {α : Type*} [DecidableEq α] (W : Finset α) (arr : α → α → Prop) :
    Prop where
  mem_left : ∀ x y, arr x y → x ∈ W
  mem_right : ∀ x y, arr x y → y ∈ W
  irrefl : ∀ x, ¬ arr x x
  unique_in : ∀ y x₁ x₂, arr x₁ y → arr x₂ y → x₁ = x₂
  unique_out : ∀ x y₁ y₂, arr x y₁ → arr x y₂ → y₁ = y₂

section FuncDigraphDecomp

variable {α : Type*} [DecidableEq α] {W : Finset α} {arr : α → α → Prop}

private noncomputable def fdNext (arr : α → α → Prop) (x : α) : Option α :=
  if h : ∃ y, arr x y then some (Classical.choose h) else none

private noncomputable def fdPrev (arr : α → α → Prop) (y : α) : Option α :=
  if h : ∃ x, arr x y then some (Classical.choose h) else none

private noncomputable def fdWalk (arr : α → α → Prop) (s : α) : ℕ → Option α
  | 0 => some s
  | n + 1 => (fdWalk arr s n).bind (fdNext arr)

private lemma fdNext_eq_some (hfd : FuncDigraph W arr) {x y : α} :
    fdNext arr x = some y ↔ arr x y := by
  unfold fdNext
  split_ifs with h
  · constructor
    · intro heq
      have hcy := Option.some.inj heq
      exact hcy ▸ Classical.choose_spec h
    · intro hxy
      exact congrArg some (hfd.unique_out x _ y (Classical.choose_spec h) hxy)
  · constructor
    · intro heq; exact absurd heq (by simp)
    · intro hxy; exact absurd ⟨y, hxy⟩ h

private lemma fdPrev_eq_some (hfd : FuncDigraph W arr) {x y : α} :
    fdPrev arr y = some x ↔ arr x y := by
  unfold fdPrev
  split_ifs with h
  · constructor
    · intro heq
      have hcx := Option.some.inj heq
      exact hcx ▸ Classical.choose_spec h
    · intro hxy
      exact congrArg some (hfd.unique_in y _ x (Classical.choose_spec h) hxy)
  · constructor
    · intro heq; exact absurd heq (by simp)
    · intro hxy; exact absurd ⟨x, hxy⟩ h

private lemma fdWalk_step (hfd : FuncDigraph W arr) {s x y : α} {n : ℕ}
    (hx : fdWalk arr s n = some x) (hy : fdWalk arr s (n + 1) = some y) :
    arr x y := by
  simp only [fdWalk, hx, Option.bind_some] at hy
  exact (fdNext_eq_some hfd).mp hy

private lemma fdWalk_none_mono {s : α} {n m : ℕ} (hnm : n ≤ m)
    (hn : fdWalk arr s n = none) : fdWalk arr s m = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction k with
  | zero => simpa using hn
  | succ k ih => simp [fdWalk, ih]

private lemma fdWalk_mem (hfd : FuncDigraph W arr) {s : α} (hs : s ∈ W) :
    ∀ n x, fdWalk arr s n = some x → x ∈ W := by
  intro n
  induction n with
  | zero => intro x hx; exact (Option.some.inj hx) ▸ hs
  | succ n ih =>
    intro x hx
    cases hprev : fdWalk arr s n with
    | none => simp [fdWalk, hprev] at hx
    | some u =>
      exact hfd.mem_right u x (fdWalk_step hfd hprev hx)

private lemma fdWalk_inj_from_start (hfd : FuncDigraph W arr) {s : α}
    (hstart : ∀ u, ¬ arr u s) :
    ∀ n m x, fdWalk arr s n = some x → fdWalk arr s m = some x → n = m := by
  intro n
  induction n with
  | zero =>
    intro m x h0 hm
    have hxs : s = x := Option.some.inj h0
    subst hxs
    cases m with
    | zero => rfl
    | succ m' =>
      cases hp : fdWalk arr s m' with
      | none => simp [fdWalk, hp] at hm
      | some u => exact False.elim (hstart u (fdWalk_step hfd hp hm))
  | succ n ih =>
    intro m x hn hm
    cases hp : fdWalk arr s n with
    | none => simp [fdWalk, hp] at hn
    | some u =>
      cases m with
      | zero =>
        have hxs : s = x := Option.some.inj hm
        subst hxs
        exact False.elim (hstart u (fdWalk_step hfd hp hn))
      | succ m' =>
        cases hq : fdWalk arr s m' with
        | none => simp [fdWalk, hq] at hm
        | some v =>
          have huv : u = v :=
            hfd.unique_in x u v (fdWalk_step hfd hp hn) (fdWalk_step hfd hq hm)
          rw [ih m' u hp (huv ▸ hq)]

private lemma fdWalk_terminates (hfd : FuncDigraph W arr) {s : α}
    (hs : s ∈ W) (hstart : ∀ u, ¬ arr u s) :
    ∃ n : ℕ, fdWalk arr s n = none := by
  by_contra h
  push_neg at h
  let f : Fin (W.card + 1) → α := fun i => (fdWalk arr s i.1).get (Option.isSome_iff_ne_none.mpr (h i.1))
  have hf_mem : ∀ i : Fin (W.card + 1), f i ∈ W := fun i =>
    fdWalk_mem hfd hs i.1 (f i) (Option.some_get _).symm
  have hf_inj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (fdWalk_inj_from_start hfd hstart i.1 j.1 (f i)
      (Option.some_get _).symm (hij ▸ (Option.some_get _).symm))
  have hcard : Fintype.card (Fin (W.card + 1)) ≤ W.card := by
    calc Fintype.card (Fin (W.card + 1))
        = (Finset.univ.image f).card := by
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
      _ ≤ W.card := Finset.card_le_card (fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hf_mem i)
  rw [Fintype.card_fin] at hcard
  omega

private noncomputable def fdPathLen (hfd : FuncDigraph W arr) (s : α) : ℕ :=
  if h : s ∈ W ∧ ∀ u, ¬ arr u s then Nat.find (fdWalk_terminates hfd h.1 h.2) else 0

private lemma fdPathLen_pos (hfd : FuncDigraph W arr) {s : α}
    (hs : s ∈ W) (hstart : ∀ u, ¬ arr u s) : 1 ≤ fdPathLen hfd s := by
  unfold fdPathLen
  rw [dif_pos ⟨hs, hstart⟩]
  have hspec := Nat.find_spec (fdWalk_terminates hfd hs hstart)
  by_contra h0
  have hzero : Nat.find (fdWalk_terminates hfd hs hstart) = 0 := by omega
  rw [hzero] at hspec
  simp [fdWalk] at hspec

private lemma fdWalk_isSome_of_lt (hfd : FuncDigraph W arr) {s : α}
    (hs : s ∈ W) (hstart : ∀ u, ¬ arr u s) {k : ℕ} (hk : k < fdPathLen hfd s) :
    (fdWalk arr s k).isSome := by
  unfold fdPathLen at hk
  rw [dif_pos ⟨hs, hstart⟩] at hk
  exact Option.isSome_iff_ne_none.mpr (Nat.find_min (fdWalk_terminates hfd hs hstart) hk)

private noncomputable def fdPathAt (hfd : FuncDigraph W arr) (s : α) (k : ℕ) : α :=
  if h : (fdWalk arr s k).isSome then (fdWalk arr s k).get h else s

private lemma fdPathAt_spec (hfd : FuncDigraph W arr) {s : α}
    (hs : s ∈ W) (hstart : ∀ u, ¬ arr u s) {k : ℕ} (hk : k < fdPathLen hfd s) :
    fdWalk arr s k = some (fdPathAt hfd s k) := by
  have hsome := fdWalk_isSome_of_lt hfd hs hstart hk
  unfold fdPathAt
  rw [dif_pos hsome]
  exact (Option.some_get hsome).symm

private lemma fdPathAt_zero (hfd : FuncDigraph W arr) {s : α}
    (hs : s ∈ W) (hstart : ∀ u, ¬ arr u s) : fdPathAt hfd s 0 = s := by
  have h := fdPathAt_spec hfd hs hstart (Nat.lt_of_lt_of_le Nat.zero_lt_one (fdPathLen_pos hfd hs hstart))
  simp [fdWalk] at h
  exact h.symm

private lemma fdPathAt_adj (hfd : FuncDigraph W arr) {s : α}
    (hs : s ∈ W) (hstart : ∀ u, ¬ arr u s) {k : ℕ} (hk : k + 1 < fdPathLen hfd s) :
    arr (fdPathAt hfd s k) (fdPathAt hfd s (k + 1)) :=
  fdWalk_step hfd
    (fdPathAt_spec hfd hs hstart (Nat.lt_of_succ_lt hk))
    (fdPathAt_spec hfd hs hstart hk)

private lemma fdPathAt_end (hfd : FuncDigraph W arr) {s : α}
    (hs : s ∈ W) (hstart : ∀ u, ¬ arr u s) :
    ∀ y, ¬ arr (fdPathAt hfd s (fdPathLen hfd s - 1)) y := by
  intro y hy
  have hpos := fdPathLen_pos hfd hs hstart
  have hspec := fdPathAt_spec hfd hs hstart (show fdPathLen hfd s - 1 < fdPathLen hfd s by omega)
  have hnone : fdWalk arr s (fdPathLen hfd s) = none := by
    unfold fdPathLen
    rw [dif_pos ⟨hs, hstart⟩]
    exact Nat.find_spec (fdWalk_terminates hfd hs hstart)
  have hsucc : fdPathLen hfd s = (fdPathLen hfd s - 1) + 1 := by omega
  rw [hsucc, fdWalk, hspec, Option.bind_some, (fdNext_eq_some hfd).mpr hy] at hnone
  exact absurd hnone (by simp)

private lemma fdPathAt_disjoint (hfd : FuncDigraph W arr) {s₁ s₂ : α}
    (hs₁ : s₁ ∈ W) (hstart₁ : ∀ u, ¬ arr u s₁)
    (hs₂ : s₂ ∈ W) (hstart₂ : ∀ u, ¬ arr u s₂)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < fdPathLen hfd s₁) (hk₂ : k₂ < fdPathLen hfd s₂)
    (heq : fdPathAt hfd s₁ k₁ = fdPathAt hfd s₂ k₂) : s₁ = s₂ ∧ k₁ = k₂ := by
  have hback : ∀ m, ∀ k₁ k₂, k₁ < fdPathLen hfd s₁ → k₂ < fdPathLen hfd s₂ →
      k₁ + k₂ = m → fdPathAt hfd s₁ k₁ = fdPathAt hfd s₂ k₂ → s₁ = s₂ ∧ k₁ = k₂ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro a b ha hb hm hab
      cases a with
      | zero =>
        rw [fdPathAt_zero hfd hs₁ hstart₁] at hab
        cases b with
        | zero =>
          rw [fdPathAt_zero hfd hs₂ hstart₂] at hab
          exact ⟨hab, rfl⟩
        | succ b' =>
          exact False.elim (hstart₁ (fdPathAt hfd s₂ b') (hab ▸ fdPathAt_adj hfd hs₂ hstart₂ hb))
      | succ a' =>
        cases b with
        | zero =>
          rw [fdPathAt_zero hfd hs₂ hstart₂] at hab
          exact False.elim (hstart₂ (fdPathAt hfd s₁ a') (hab.symm ▸ fdPathAt_adj hfd hs₁ hstart₁ ha))
        | succ b' =>
          have hprev : fdPathAt hfd s₁ a' = fdPathAt hfd s₂ b' :=
            hfd.unique_in _ _ _
              (fdPathAt_adj hfd hs₁ hstart₁ ha)
              (hab ▸ fdPathAt_adj hfd hs₂ hstart₂ hb)
          obtain ⟨hs, hk⟩ := ih (a' + b') (by omega) a' b'
            (Nat.lt_of_succ_lt ha) (Nat.lt_of_succ_lt hb) rfl hprev
          exact ⟨hs, by omega⟩
  exact hback (k₁ + k₂) k₁ k₂ hk₁ hk₂ rfl heq

private noncomputable def fdStarts (W : Finset α) (arr : α → α → Prop) : Finset α :=
  W.filter (fun s => ∀ u, ¬ arr u s)

private noncomputable def fdEnds (W : Finset α) (arr : α → α → Prop) : Finset α :=
  W.filter (fun e => ∀ y, ¬ arr e y)

private noncomputable def fdPathEnd (hfd : FuncDigraph W arr) (s : α) : α :=
  fdPathAt hfd s (fdPathLen hfd s - 1)

private lemma fdPathEnd_bij (hfd : FuncDigraph W arr) :
    (fdEnds W arr).card = (fdStarts W arr).card ∧
    ∀ e ∈ fdEnds W arr, ∃ s ∈ fdStarts W arr, fdPathEnd hfd s = e := by
  have hsurj : ∀ e ∈ fdEnds W arr, ∃ s ∈ fdStarts W arr, fdPathEnd hfd s = e := by
    intro e he
    have heW : e ∈ W := (Finset.mem_filter.mp he).1
    have hend : ∀ y, ¬ arr e y := (Finset.mem_filter.mp he).2
    -- Apply `fdWalk_terminates` to the reversed digraph!
    have hrev : FuncDigraph W (fun x y => arr y x) :=
      ⟨fun x y h => hfd.mem_right y x h, fun x y h => hfd.mem_left y x h,
       hfd.irrefl, fun y x₁ x₂ h₁ h₂ => hfd.unique_out y x₁ x₂ h₁ h₂,
       fun x y₁ y₂ h₁ h₂ => hfd.unique_in x y₁ y₂ h₁ h₂⟩
    let L := fdPathLen hrev e
    have hLpos := fdPathLen_pos hrev heW hend
    let s := fdPathAt hrev e (L - 1)
    have hsW : s ∈ W := fdWalk_mem hrev heW (L - 1) s (fdPathAt_spec hrev heW hend (by omega))
    have hstart : ∀ u, ¬ arr u s := fdPathAt_end hrev heW hend
    have hwalk : ∀ j ≤ L - 1, fdWalk arr s j = some (fdPathAt hrev e (L - 1 - j)) := by
      intro j hj
      induction j with
      | zero => simp [fdWalk, s]
      | succ j ih =>
        have hstep := fdPathAt_adj hrev heW hend (k := L - 1 - (j + 1)) (by omega)
        have heq_idx : L - 1 - (j + 1) + 1 = L - 1 - j := by omega
        rw [heq_idx] at hstep
        simp only [fdWalk, ih (by omega), Option.bind_some]
        exact (fdNext_eq_some hfd).mpr hstep
    have he_eq : fdWalk arr s (L - 1) = some e := by
      have h := hwalk (L - 1) le_rfl
      rw [Nat.sub_self, fdPathAt_zero hrev heW hend] at h
      exact h
    have hnone : fdWalk arr s L = none := by
      have hLsucc : L = (L - 1) + 1 := by omega
      rw [hLsucc, fdWalk, he_eq, Option.bind_some]
      unfold fdNext
      rw [dif_neg (by push_neg; exact hend)]
    have hlen_eq : fdPathLen hfd s = L := by
      unfold fdPathLen
      rw [dif_pos ⟨hsW, hstart⟩]
      apply le_antisymm
      · exact Nat.find_min' (fdWalk_terminates hfd hsW hstart) hnone
      · by_contra hlt
        push_neg at hlt
        have h0 := fdWalk_none_mono (show Nat.find (fdWalk_terminates hfd hsW hstart) ≤ L - 1 by omega)
          (Nat.find_spec (fdWalk_terminates hfd hsW hstart))
        rw [h0] at he_eq
        exact absurd he_eq (by simp)
    refine ⟨s, Finset.mem_filter.mpr ⟨hsW, hstart⟩, ?_⟩
    have hspec := fdPathAt_spec hfd hsW hstart (show fdPathLen hfd s - 1 < fdPathLen hfd s by omega)
    unfold fdPathEnd
    rw [hlen_eq] at hspec ⊢
    exact Option.some.inj (hspec.symm.trans he_eq)
  have hcard : (fdEnds W arr).card = (fdStarts W arr).card := by
    symm
    refine Finset.card_bij (fun s _ => fdPathEnd hfd s) ?_ ?_ ?_
    · intro s hs
      have ⟨hsW, hst⟩ := Finset.mem_filter.mp hs
      have hpos := fdPathLen_pos hfd hsW hst
      exact Finset.mem_filter.mpr
        ⟨fdWalk_mem hfd hsW _ _ (fdPathAt_spec hfd hsW hst (by omega)), fdPathAt_end hfd hsW hst⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      have ⟨h1W, h1st⟩ := Finset.mem_filter.mp hs₁
      have ⟨h2W, h2st⟩ := Finset.mem_filter.mp hs₂
      have h1p := fdPathLen_pos hfd h1W h1st
      have h2p := fdPathLen_pos hfd h2W h2st
      exact (fdPathAt_disjoint hfd h1W h1st h2W h2st (by omega) (by omega) heq).1
    · intro e he
      obtain ⟨s, hs, hse⟩ := hsurj e he
      exact ⟨s, hs, hse⟩
  exact ⟨hcard, hsurj⟩

/-- Full path-and-cycle decomposition of a functional digraph `(W, arr)`, bundled with
the ability to build an involution matching exposing one chosen endpoint per odd path
and one chosen vertex per odd cycle. -/
private lemma fd_involution_matching (hfd : FuncDigraph W arr)
    (flipPath : α → Bool)
    (pickCyc : Finset α → α)
    (hpick : ∀ O : Finset α, O.Nonempty → pickCyc O ∈ O) :
    ∃ (OddCyc : Finset (Finset α)) (mate : α → α),
      -- (1) Odd cycles are pairwise disjoint subsets of W, each with an injective cyclic ordering
      (∀ O ∈ OddCyc, O ⊆ W ∧ Odd O.card ∧ 3 ≤ O.card ∧
        ∃ (f : Fin O.card → α), Function.Injective f ∧
          (∀ r, f r ∈ O) ∧ (∀ r, arr (f r) (f (finSucc r)))) ∧
      (∀ O₁ ∈ OddCyc, ∀ O₂ ∈ OddCyc, O₁ ≠ O₂ → Disjoint O₁ O₂) ∧
      (∀ O ∈ OddCyc, ∀ s ∈ fdStarts W arr, ∀ k < fdPathLen hfd s, fdPathAt hfd s k ∉ O) ∧
      -- (2) Every odd directed cycle of `arr` in `W` has its vertices equal to some `O ∈ OddCyc`
      (∀ (k : ℕ) (f : Fin k → α), Odd k → 3 ≤ k → Function.Injective f →
        (∀ r, arr (f r) (f (finSucc r))) →
        ∃ O ∈ OddCyc, ∀ r, f r ∈ O) ∧
      -- (3) `mate` is an involution on `α` along `arr`-edges, fixing `α \ W`
      Function.Involutive mate ∧
      (∀ x, x ∉ W → mate x = x) ∧
      (∀ x, mate x ≠ x → arr x (mate x) ∨ arr (mate x) x) ∧
      -- (4) Every 2-vertex path `s → e` is matched by `mate`
      (∀ s ∈ fdStarts W arr, fdPathLen hfd s = 2 →
        mate s = fdPathEnd hfd s ∧ mate (fdPathEnd hfd s) = s) ∧
      -- (5) Exact fixed points of `mate` in `W`: one per odd path (chosen by `flipPath`)
      --     and `pickCyc O` for each `O ∈ OddCyc`
      (∀ x ∈ W, mate x = x ↔
        (∃ s ∈ fdStarts W arr, Odd (fdPathLen hfd s) ∧
          x = if flipPath s then fdPathEnd hfd s else s) ∨
        (∃ O ∈ OddCyc, x = pickCyc O)) := by
  classical
  let Starts := fdStarts W arr
  let pathVerts : α → Finset α := fun s =>
    (Finset.range (fdPathLen hfd s)).image (fdPathAt hfd s)
  let PathVerts : Finset α := Starts.biUnion pathVerts
  have hPV_sub : PathVerts ⊆ W := by
    intro x hx
    obtain ⟨s, hs, hxP⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxP
    have ⟨hsW, hst⟩ := Finset.mem_filter.mp hs
    exact fdWalk_mem hfd hsW k _ (fdPathAt_spec hfd hsW hst (Finset.mem_range.mp hk))
  let Cyc : Finset α := W \ PathVerts
  -- Every vertex in `Cyc` has a unique predecessor in `Cyc`
  have hCyc_pred : ∀ v ∈ Cyc, ∃ u ∈ Cyc, arr u v := by
    intro v hv
    have hvW := (Finset.mem_sdiff.mp hv).1
    have hvNP := (Finset.mem_sdiff.mp hv).2
    have hex : ∃ u, arr u v := by
      by_contra hno; push_neg at hno
      have hvS : v ∈ Starts := Finset.mem_filter.mpr ⟨hvW, hno⟩
      have hpos := fdPathLen_pos hfd hvW hno
      apply hvNP
      refine Finset.mem_biUnion.mpr ⟨v, hvS, Finset.mem_image.mpr
        ⟨0, Finset.mem_range.mpr (by omega), fdPathAt_zero hfd hvW hno⟩⟩
    obtain ⟨u, huv⟩ := hex
    have huW := hfd.mem_left u v huv
    have huNP : u ∉ PathVerts := by
      intro huP
      obtain ⟨s, hs, huPs⟩ := Finset.mem_biUnion.mp huP
      obtain ⟨k, hk, hku⟩ := Finset.mem_image.mp huPs
      have ⟨hsW, hst⟩ := Finset.mem_filter.mp hs
      have hkl := Finset.mem_range.mp hk
      have hk1 : k + 1 < fdPathLen hfd s := by
        by_contra hge
        have hkeq : k = fdPathLen hfd s - 1 := by omega
        rw [hkeq] at hku
        exact fdPathAt_end hfd hsW hst v (hku ▸ huv)
      have hkv : fdPathAt hfd s (k + 1) = v :=
        hfd.unique_out u _ v (hku ▸ fdPathAt_adj hfd hsW hst hk1) huv
      exact hvNP (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr
        ⟨k + 1, Finset.mem_range.mpr hk1, hkv⟩⟩)
    exact ⟨u, Finset.mem_sdiff.mpr ⟨huW, huNP⟩, huv⟩
  let predFn : Cyc → Cyc := fun v =>
    ⟨Classical.choose (hCyc_pred v.1 v.2), (Classical.choose_spec (hCyc_pred v.1 v.2)).1⟩
  have hpred_arr : ∀ v : Cyc, arr (predFn v).1 v.1 := fun v =>
    (Classical.choose_spec (hCyc_pred v.1 v.2)).2
  have hpred_inj : Function.Injective predFn := fun v₁ v₂ h =>
    Subtype.ext (hfd.unique_out _ v₁.1 v₂.1 (h ▸ hpred_arr v₁) (hpred_arr v₂))
  let σ : Equiv.Perm Cyc := (Equiv.ofBijective predFn (Finite.injective_iff_bijective.mp hpred_inj)).symm
  have hσ_arr : ∀ v : Cyc, arr v.1 (σ v).1 := fun v => by
    have h1 := hpred_arr (σ v)
    have h2 : predFn (σ v) = v := (Equiv.ofBijective predFn _).apply_symm_apply v
    rwa [h2] at h1
  -- Orbits of `σ` lifted to `Finset α`
  let orbCyc : Cyc → Finset Cyc := fun v =>
    Finset.univ.filter (fun w : Cyc => ∃ n : ℕ, (σ^[n]) v = w)
  have hpow_iter : ∀ (m : ℕ) (x : Cyc), (σ^[m]) x = (σ ^ m) x := by
    intro m; induction m with
    | zero => intro x; rfl
    | succ m ih => intro x; rw [Function.iterate_succ_apply', ih, pow_succ']; rfl
  have horb_mem : ∀ v : Cyc, v ∈ orbCyc v := fun v =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
  have horb_eq : ∀ u v : Cyc, v ∈ orbCyc u → orbCyc v = orbCyc u := by
    intro u v hvu
    obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hvu).2
    ext w
    simp only [orbCyc, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨n + m, by rw [Function.iterate_add_apply, hm]⟩
    · rintro ⟨n, rfl⟩
      let ord := orderOf σ
      have hord : 0 < ord := orderOf_pos σ
      have hpow : ∀ r : ℕ, (σ^[r * ord]) u = u := by
        intro r; induction r with
        | zero => simp
        | succ r ih =>
          rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hpow_iter, pow_orderOf_eq_one]
          rfl
      have hle : m ≤ n + m * ord := by nlinarith
      refine ⟨n + m * ord - m, ?_⟩
      rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel hle,
        Function.iterate_add_apply, hpow m]
  let AllOrbs : Finset (Finset α) := Finset.univ.image (fun v : Cyc => (orbCyc v).image Subtype.val)
  let OddCyc : Finset (Finset α) := AllOrbs.filter (fun O => Odd O.card)
  -- For any `O ∈ AllOrbs` and `v₀ : Cyc` with `v₀.1 ∈ O`, `O` is parameterized by `r : Fin O.card ↦ (σ^[r]) v₀`
  have horb_param : ∀ O ∈ AllOrbs, ∀ v₀ : Cyc, v₀.1 ∈ O →
      let k := O.card
      (0 < k ∧ (σ^[k]) v₀ = v₀ ∧
       (∀ r₁ r₂ : Fin k, (σ^[r₁.1]) v₀ = (σ^[r₂.1]) v₀ → r₁ = r₂) ∧
       (∀ w : Cyc, w.1 ∈ O ↔ ∃ r : Fin k, (σ^[r.1]) v₀ = w) ∧
       (∀ r : Fin k, ((σ^[r.1]) v₀).1 ∈ O) ∧
       (∀ r : Fin k, arr ((σ^[r.1]) v₀).1 ((σ^[(finSucc r).1]) v₀).1)) := by
    intro O hO v₀ hv₀
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hO
    obtain ⟨w₀, hw₀, hw₀eq⟩ := Finset.mem_image.mp hv₀
    have hv₀w : w₀ = v₀ := Subtype.ext hw₀eq
    subst w₀
    have hOeq : orbCyc v₀ = orbCyc u := horb_eq u v₀ hw₀
    have hex_pos : ∃ n : ℕ, 0 < n ∧ (σ^[n]) v₀ = v₀ :=
      ⟨orderOf σ, orderOf_pos σ, by rw [hpow_iter, pow_orderOf_eq_one]; rfl⟩
    let p := Nat.find hex_pos
    have hp_spec : 0 < p ∧ (σ^[p]) v₀ = v₀ := Nat.find_spec hex_pos
    have hp_min : ∀ m, 0 < m → m < p → (σ^[m]) v₀ ≠ v₀ := fun m hm hlt h =>
      Nat.find_min hex_pos hlt ⟨hm, h⟩
    have hmod : ∀ n : ℕ, (σ^[n]) v₀ = (σ^[n % p]) v₀ := by
      intro n
      have hmul : ∀ q, (σ^[p * q]) v₀ = v₀ := by
        intro q; induction q with
        | zero => rfl
        | succ q ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hp_spec.2]
      conv_lhs => rw [← Nat.div_add_mod n p, add_comm, Function.iterate_add_apply, hmul]
    have hinj : ∀ r₁ r₂ : Fin p, (σ^[r₁.1]) v₀ = (σ^[r₂.1]) v₀ → r₁ = r₂ := by
      have haux : ∀ a b : Fin p, a.1 < b.1 → (σ^[a.1]) v₀ ≠ (σ^[b.1]) v₀ := by
        intro a b hlt hEq
        have h1 : (σ^[a.1]) ((σ^[b.1 - a.1]) v₀) = (σ^[a.1]) v₀ := by
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, hEq]
        exact hp_min (b.1 - a.1) (by omega) (by omega) (σ.injective.iterate a.1 h1)
      intro r₁ r₂ hEq
      rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq | hgt
      · exact (haux r₁ r₂ hlt hEq).elim
      · exact Fin.ext heq
      · exact (haux r₂ r₁ hgt hEq.symm).elim
    have horb_img : orbCyc v₀ = Finset.univ.image (fun r : Fin p => (σ^[r.1]) v₀) := by
      ext w
      simp only [orbCyc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨n, rfl⟩; exact ⟨⟨n % p, Nat.mod_lt n hp_spec.1⟩, (hmod n).symm⟩
      · rintro ⟨r, rfl⟩; exact ⟨r.1, rfl⟩
    have hcard_eq : ((orbCyc u).image Subtype.val).card = p := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, ← hOeq, horb_img,
        Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    dsimp only
    rw [hcard_eq]
    refine ⟨hp_spec.1, hp_spec.2, hinj, ?_, ?_, ?_⟩
    · intro w
      rw [← hOeq, Finset.mem_image]
      constructor
      · rintro ⟨w', hw', hww⟩
        have hww' : w' = w := Subtype.ext hww
        subst hww'
        rw [horb_img] at hw'
        obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hw'
        exact ⟨r, hr⟩
      · rintro ⟨r, rfl⟩
        exact ⟨(σ^[r.1]) v₀, horb_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r), rfl⟩
    · intro r
      rw [← hOeq]
      exact Finset.mem_image_of_mem Subtype.val
        (horb_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r))
    · intro r
      have hstep : (σ^[(finSucc r).1]) v₀ = σ ((σ^[r.1]) v₀) := by
        simp only [finSucc]; rw [← hmod (r.1 + 1), Function.iterate_succ_apply']
      rw [hstep]
      exact hσ_arr ((σ^[r.1]) v₀)
  -- For every `O ∈ AllOrbs`, choose its base point `baseO O : Cyc` (`pickCyc O` for odd, arbitrary for even)
  have hO_sub_Cyc : ∀ O ∈ AllOrbs, ∀ x ∈ O, x ∈ Cyc := by
    intro O hO x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hO
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
    exact w.2
  have hO_ne : ∀ O ∈ AllOrbs, O.Nonempty := by
    intro O hO
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hO
    exact ⟨u.1, Finset.mem_image_of_mem Subtype.val (horb_mem u)⟩
  let baseO : ∀ O : Finset α, O ∈ AllOrbs → Cyc := fun O hO =>
    ⟨pickCyc O, hO_sub_Cyc O hO (pickCyc O) (hpick O (hO_ne O hO))⟩
  -- For any `v ∈ Cyc`, unique orbit `O_v ∈ AllOrbs` containing `v.1`
  have hO_disj : ∀ O₁ ∈ AllOrbs, ∀ O₂ ∈ AllOrbs, O₁ ≠ O₂ → Disjoint O₁ O₂ := by
    intro O₁ h1 O₂ h2 hne
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp h2
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨w₁, hw1, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨w₂, hw2, hweq⟩ := Finset.mem_image.mp hx2
    have hw : w₁ = w₂ := Subtype.ext hweq.symm
    subst hw
    exact hne (congrArg (Finset.image Subtype.val) ((horb_eq u₁ w₁ hw1).symm.trans (horb_eq u₂ w₁ hw2)))
  -- Define `mate : α → α` piecewise on paths and cycles!
  -- On a path of length `L` with flip `fl : Bool`, index `i < L` pairs with `pairIdx L fl i`:
  let pairIdx : ℕ → Bool → ℕ → ℕ := fun L fl i =>
    if Even L then
      if i % 2 = 0 then i + 1 else i - 1
    else if fl then
      if i = L - 1 then i else if i % 2 = 0 then i + 1 else i - 1
    else
      if i = 0 then i else if i % 2 = 1 then i + 1 else i - 1
  have hpair_lt : ∀ L fl i, i < L → pairIdx L fl i < L := by
    intro L fl i hi
    simp only [pairIdx]
    by_cases he : Even L
    · rw [if_pos he]
      rcases he with ⟨m, hm⟩
      split_ifs <;> omega
    · rw [if_neg he]
      have hodd : L % 2 = 1 := by rw [Nat.even_iff] at he; omega
      cases fl <;> simp <;> split_ifs <;> omega
  have hpair_inv : ∀ L fl i, i < L → pairIdx L fl (pairIdx L fl i) = i := by
    intro L fl i hi
    simp only [pairIdx]
    by_cases he : Even L
    · rw [if_pos he, if_pos he]
      rcases he with ⟨m, hm⟩
      by_cases hi2 : i % 2 = 0
      · rw [if_pos hi2, if_neg (by omega)]; omega
      · rw [if_neg hi2, if_pos (by omega)]; omega
    · rw [if_neg he, if_neg he]
      have hodd : L % 2 = 1 := by rw [Nat.even_iff] at he; omega
      cases fl
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h0 : i = 0
        · simp [h0]
        · rw [if_neg h0]
          by_cases hi1 : i % 2 = 1
          · rw [if_pos hi1, if_neg (by omega), if_neg (by omega)]; omega
          · rw [if_neg hi1, if_neg (by omega), if_pos (by omega)]; omega
      · simp only [↓reduceIte]
        by_cases hlast : i = L - 1
        · simp [hlast]
        · rw [if_neg hlast]
          by_cases hi2 : i % 2 = 0
          · rw [if_pos hi2, if_neg (by omega), if_neg (by omega)]; omega
          · rw [if_neg hi2, if_neg (by omega), if_pos (by omega)]; omega
  have hpair_adj : ∀ L fl i, i < L → pairIdx L fl i ≠ i →
      pairIdx L fl i = i + 1 ∨ i = pairIdx L fl i + 1 := by
    intro L fl i hi hne
    simp only [pairIdx] at hne ⊢
    split_ifs at hne ⊢ <;> omega
  have hpair_fix : ∀ L fl i, i < L → (pairIdx L fl i = i ↔
      Odd L ∧ i = if fl then L - 1 else 0) := by
    intro L fl i hi
    simp only [pairIdx]
    by_cases he : Even L
    · rw [if_pos he]
      have hno : ¬ Odd L := Nat.not_odd_iff_even.mpr he
      split_ifs <;> simp [hno] <;> omega
    · rw [if_neg he]
      have ho : Odd L := Nat.not_even_iff_odd.mp he
      cases fl <;> simp [ho] <;> split_ifs <;> omega
  -- Helper: unique `(s, i)` for `x ∈ PathVerts`
  have hex_path : ∀ x ∈ PathVerts, ∃ s ∈ Starts, ∃ i < fdPathLen hfd s, fdPathAt hfd s i = x := by
    intro x hx
    obtain ⟨s, hs, hxP⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hxP
    exact ⟨s, hs, i, Finset.mem_range.mp hi, hix⟩
  -- Helper: unique `(O, r)` for `x ∈ Cyc`
  have hex_cyc : ∀ x ∈ Cyc, ∃ O ∈ AllOrbs, x ∈ O := fun x hx =>
    ⟨(orbCyc ⟨x, hx⟩).image Subtype.val, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      Finset.mem_image_of_mem Subtype.val (horb_mem ⟨x, hx⟩)⟩
  let mate : α → α := fun x =>
    if hxP : x ∈ PathVerts then
      let s := Classical.choose (hex_path x hxP)
      let i := Classical.choose (Classical.choose_spec (hex_path x hxP)).2
      fdPathAt hfd s (pairIdx (fdPathLen hfd s) (flipPath s) i)
    else if hxC : x ∈ Cyc then
      let O := (orbCyc ⟨x, hxC⟩).image Subtype.val
      have hO : O ∈ AllOrbs := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      let v₀ := baseO O hO
      have hv₀ : v₀.1 ∈ O := hpick O (hO_ne O hO)
      have hxO : x ∈ O := Finset.mem_image_of_mem Subtype.val (horb_mem ⟨x, hxC⟩)
      let r : Fin O.card := Classical.choose ((horb_param O hO v₀ hv₀).2.2.2.1 ⟨x, hxC⟩ |>.mp hxO)
      ((σ^[pairIdx O.card false r.1]) v₀).1
    else x
  -- Characterize `mate` on path vertices and cycle vertices
  have hmate_path : ∀ s ∈ Starts, ∀ i < fdPathLen hfd s,
      mate (fdPathAt hfd s i) = fdPathAt hfd s (pairIdx (fdPathLen hfd s) (flipPath s) i) := by
    intro s hs i hi
    have hxP : fdPathAt hfd s i ∈ PathVerts :=
      Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩⟩
    simp only [mate, dif_pos hxP]
    set s' := Classical.choose (hex_path _ hxP)
    have hs' := (Classical.choose_spec (hex_path _ hxP)).1
    set i' := Classical.choose (Classical.choose_spec (hex_path _ hxP)).2
    have ⟨hi', heq⟩ := Classical.choose_spec (Classical.choose_spec (hex_path _ hxP)).2
    have ⟨hsW, hst⟩ := Finset.mem_filter.mp hs
    have ⟨hs'W, hst'⟩ := Finset.mem_filter.mp hs'
    obtain ⟨hsEq, hiEq⟩ := fdPathAt_disjoint hfd hs'W hst' hsW hst hi' hi heq
    have hfn : ∀ (a b : α) (j k : ℕ), a = b → j = k →
        fdPathAt hfd a (pairIdx (fdPathLen hfd a) (flipPath a) j) =
        fdPathAt hfd b (pairIdx (fdPathLen hfd b) (flipPath b) k) := by
      rintro _ _ _ _ rfl rfl; rfl
    exact hfn s' s i' i hsEq hiEq
  have hmate_cyc : ∀ O (hO : O ∈ AllOrbs) (r : Fin O.card),
      mate ((σ^[r.1]) (baseO O hO)).1 = ((σ^[pairIdx O.card false r.1]) (baseO O hO)).1 := by
    intro O hO r
    set v₀ := baseO O hO
    have hv₀ : v₀.1 ∈ O := hpick O (hO_ne O hO)
    have hp := horb_param O hO v₀ hv₀
    set w := (σ^[r.1]) v₀
    have hwO : w.1 ∈ O := hp.2.2.2.2.1 r
    have hwC : w.1 ∈ Cyc := w.2
    have hwNP : w.1 ∉ PathVerts := (Finset.mem_sdiff.mp hwC).2
    simp only [mate, dif_neg hwNP, dif_pos hwC]
    have hO_eq : (orbCyc ⟨w.1, hwC⟩).image Subtype.val = O := by
      have h1 : (orbCyc ⟨w.1, hwC⟩).image Subtype.val ∈ AllOrbs :=
        Finset.mem_image_of_mem _ (Finset.mem_univ _)
      by_contra hne
      exact Finset.disjoint_left.mp (hO_disj _ h1 O hO hne)
        (Finset.mem_image_of_mem Subtype.val (horb_mem ⟨w.1, hwC⟩)) hwO
    have hreq : ∀ (O' : Finset α) (hO' : O' ∈ AllOrbs) (heq : O' = O) (hxO' : w.1 ∈ O'),
        ((σ^[pairIdx O'.card false
          (Classical.choose ((horb_param O' hO' (baseO O' hO') (hpick O' (hO_ne O' hO'))).2.2.2.1
            ⟨w.1, hwC⟩ |>.mp hxO')).1]) (baseO O' hO')).1 =
        ((σ^[pairIdx O.card false r.1]) v₀).1 := by
      intro O' hO' heq hxO'
      subst O'
      set r' := Classical.choose ((horb_param O hO v₀ hv₀).2.2.2.1 ⟨w.1, hwC⟩ |>.mp hxO')
      have hr' : (σ^[r'.1]) v₀ = ⟨w.1, hwC⟩ :=
        Classical.choose_spec ((horb_param O hO v₀ hv₀).2.2.2.1 ⟨w.1, hwC⟩ |>.mp hxO')
      have hrr : r' = r := hp.2.2.1 r' r (hr'.trans (Subtype.ext rfl))
      rw [hrr]
    exact hreq ((orbCyc ⟨w.1, hwC⟩).image Subtype.val)
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hO_eq
      (Finset.mem_image_of_mem Subtype.val (horb_mem ⟨w.1, hwC⟩))
  refine ⟨OddCyc, mate, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Properties of `O ∈ OddCyc`
    intro O hO
    have hOA : O ∈ AllOrbs := (Finset.mem_filter.mp hO).1
    have hOodd : Odd O.card := (Finset.mem_filter.mp hO).2
    have hOsub : O ⊆ W := fun x hx => (Finset.mem_sdiff.mp (hO_sub_Cyc O hOA x hx)).1
    set v₀ := baseO O hOA
    have hv₀ : v₀.1 ∈ O := hpick O (hO_ne O hOA)
    have hp := horb_param O hOA v₀ hv₀
    have hge3 : 3 ≤ O.card := by
      rcases hOodd with ⟨m, hm⟩
      by_contra hlt
      have h1 : O.card = 1 := by omega
      have hfix : σ v₀ = v₀ := by
        have hstep := hp.2.1
        rw [h1] at hstep; simpa using hstep
      have h1arr := hσ_arr v₀
      rw [hfix] at h1arr
      exact hfd.irrefl v₀.1 h1arr
    refine ⟨hOsub, hOodd, hge3, fun r => ((σ^[r.1]) v₀).1,
      fun r₁ r₂ h => hp.2.2.1 r₁ r₂ (Subtype.ext h), hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  · -- (1b) Pairwise disjointness of `OddCyc`
    intro O₁ h1 O₂ h2 hne
    exact hO_disj O₁ (Finset.mem_filter.mp h1).1 O₂ (Finset.mem_filter.mp h2).1 hne
  · -- (1c) Disjoint from `PathVerts`
    intro O hO s hs k hk hmem
    have hC := hO_sub_Cyc O (Finset.mem_filter.mp hO).1 _ hmem
    exact (Finset.mem_sdiff.mp hC).2
      (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩⟩)
  · -- (2) Every odd directed cycle equals some `O ∈ OddCyc`
    intro k f hkodd hk3 hfinj hfarr
    have hfW : ∀ r, f r ∈ W := fun r => hfd.mem_left _ _ (hfarr r)
    have hfNP : ∀ r, f r ∉ PathVerts := by
      intro r hrP
      obtain ⟨s, hs, i, hi, hsi⟩ := hex_path (f r) hrP
      have ⟨hsW, hst⟩ := Finset.mem_filter.mp hs
      -- Walk forward from `f r` along `f`: never hits `none`!
      have hstep_walk : ∀ n : ℕ, fdWalk arr s (i + n) = some (f ⟨(r.1 + n) % k, Nat.mod_lt _ (by omega)⟩) := by
        intro n; induction n with
        | zero =>
          simpa [Nat.mod_eq_of_lt r.2, hsi] using fdPathAt_spec hfd hsW hst hi
        | succ n ih =>
          rw [← Nat.add_assoc, fdWalk, ih, Option.bind_some]
          have hsucc_eq : finSucc (⟨(r.1 + n) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(r.1 + (n + 1)) % k, Nat.mod_lt _ (by omega)⟩ := by
            ext; simp [finSucc, Nat.add_assoc]
          rw [← hsucc_eq]
          exact (fdNext_eq_some hfd).mpr (hfarr _)
      have hnone : fdWalk arr s (fdPathLen hfd s) = none := by
        unfold fdPathLen; rw [dif_pos ⟨hsW, hst⟩]
        exact Nat.find_spec (fdWalk_terminates hfd hsW hst)
      have hle : i ≤ fdPathLen hfd s := le_of_lt hi
      have hsome := hstep_walk (fdPathLen hfd s - i)
      rw [Nat.add_sub_of_le hle, hnone] at hsome
      exact absurd hsome (by simp)
    have hfC : ∀ r, f r ∈ Cyc := fun r => Finset.mem_sdiff.mpr ⟨hfW r, hfNP r⟩
    let v0 : Cyc := ⟨f ⟨0, by omega⟩, hfC ⟨0, by omega⟩⟩
    have hσf : ∀ r : Fin k, σ ⟨f r, hfC r⟩ = ⟨f (finSucc r), hfC (finSucc r)⟩ := fun r =>
      Subtype.ext (hfd.unique_out (f r) _ _ (hσ_arr ⟨f r, hfC r⟩) (hfarr r))
    have hiter : ∀ n : ℕ, (σ^[n]) v0 = ⟨f ⟨n % k, Nat.mod_lt _ (by omega)⟩, hfC _⟩ := by
      intro n; induction n with
      | zero => simp [v0]
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, hσf]
        apply Subtype.ext
        show f (finSucc ⟨n % k, Nat.mod_lt _ (by omega)⟩) = f ⟨(n + 1) % k, Nat.mod_lt _ (by omega)⟩
        congr 1; ext; simp [finSucc]
    let O := (orbCyc v0).image Subtype.val
    have hOA : O ∈ AllOrbs := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hO_eq : O = Finset.univ.image f := by
      ext x
      simp only [O, orbCyc, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, ⟨n, rfl⟩, rfl⟩
        rw [hiter n]; exact ⟨⟨n % k, Nat.mod_lt _ (by omega)⟩, rfl⟩
      · rintro ⟨r, rfl⟩
        refine ⟨⟨f r, hfC r⟩, ⟨r.1, ?_⟩, rfl⟩
        rw [hiter r.1]
        apply Subtype.ext
        show f ⟨r.1 % k, Nat.mod_lt _ (by omega)⟩ = f r
        congr 1; ext; exact Nat.mod_eq_of_lt r.2
    have hOcard : O.card = k := by
      rw [hO_eq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    refine ⟨O, Finset.mem_filter.mpr ⟨hOA, hOcard ▸ hkodd⟩, fun r => ?_⟩
    rw [hO_eq]; exact Finset.mem_image_of_mem f (Finset.mem_univ r)
  · -- (3a) Involution `mate (mate x) = x`
    intro x
    by_cases hxP : x ∈ PathVerts
    · obtain ⟨s, hs, i, hi, rfl⟩ := hex_path x hxP
      rw [hmate_path s hs i hi,
        hmate_path s hs _ (hpair_lt _ _ _ hi), hpair_inv _ _ _ hi]
    · by_cases hxC : x ∈ Cyc
      · let O := (orbCyc ⟨x, hxC⟩).image Subtype.val
        have hO : O ∈ AllOrbs := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        set v₀ := baseO O hO
        have hv₀ : v₀.1 ∈ O := hpick O (hO_ne O hO)
        have hxO : x ∈ O := Finset.mem_image_of_mem Subtype.val (horb_mem ⟨x, hxC⟩)
        obtain ⟨r, hr⟩ := (horb_param O hO v₀ hv₀).2.2.2.1 ⟨x, hxC⟩ |>.mp hxO
        have hxr : x = ((σ^[r.1]) v₀).1 := (congrArg Subtype.val hr).symm
        rw [hxr, hmate_cyc O hO r]
        let r' : Fin O.card := ⟨pairIdx O.card false r.1, hpair_lt _ _ _ r.2⟩
        change mate ((σ^[r'.1]) (baseO O hO)).1 = _
        rw [hmate_cyc O hO r']
        simp only [r', hpair_inv _ _ _ r.2]
        rfl
      · simp [mate, dif_neg hxP, dif_neg hxC]
  · -- (3b) Fixes `α \ W`
    intro x hxW
    have hxP : x ∉ PathVerts := fun h => hxW (hPV_sub h)
    have hxC : x ∉ Cyc := fun h => hxW (Finset.mem_sdiff.mp h).1
    simp [mate, dif_neg hxP, dif_neg hxC]
  · -- (3c) Non-fixed points follow `arr` edges
    intro x hne
    by_cases hxP : x ∈ PathVerts
    · obtain ⟨s, hs, i, hi, rfl⟩ := hex_path x hxP
      have ⟨hsW, hst⟩ := Finset.mem_filter.mp hs
      rw [hmate_path s hs i hi] at hne ⊢
      have hij : pairIdx (fdPathLen hfd s) (flipPath s) i ≠ i := fun h => hne (by rw [h])
      have hlt := hpair_lt (fdPathLen hfd s) (flipPath s) i hi
      rcases hpair_adj (fdPathLen hfd s) (flipPath s) i hi hij with h1 | h2
      · left; rw [h1]; exact fdPathAt_adj hfd hsW hst (h1 ▸ hlt)
      · right
        have hstep := fdPathAt_adj hfd hsW hst (k := pairIdx (fdPathLen hfd s) (flipPath s) i) (by omega)
        rwa [← h2] at hstep
    · by_cases hxC : x ∈ Cyc
      · let O := (orbCyc ⟨x, hxC⟩).image Subtype.val
        have hO : O ∈ AllOrbs := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        set v₀ := baseO O hO
        have hv₀ : v₀.1 ∈ O := hpick O (hO_ne O hO)
        have hp := horb_param O hO v₀ hv₀
        have hxO : x ∈ O := Finset.mem_image_of_mem Subtype.val (horb_mem ⟨x, hxC⟩)
        obtain ⟨r, hr⟩ := hp.2.2.2.1 ⟨x, hxC⟩ |>.mp hxO
        have hxr : x = ((σ^[r.1]) v₀).1 := (congrArg Subtype.val hr).symm
        rw [hxr, hmate_cyc O hO r] at hne ⊢
        have hij : pairIdx O.card false r.1 ≠ r.1 := fun h => hne (by rw [h])
        have hlt := hpair_lt O.card false r.1 r.2
        rcases hpair_adj O.card false r.1 r.2 hij with h1 | h2
        · left
          rw [h1, Function.iterate_succ_apply']
          exact hσ_arr ((σ^[r.1]) v₀)
        · right
          have hstep := hσ_arr ((σ^[pairIdx O.card false r.1]) v₀)
          rw [← Function.iterate_succ_apply' σ] at hstep
          change arr ((σ^[pairIdx O.card false r.1]) v₀).1 ((σ^[pairIdx O.card false r.1 + 1]) v₀).1 at hstep
          rw [← h2] at hstep
          exact hstep
      · simp [mate, dif_neg hxP, dif_neg hxC] at hne
  · -- (4) 2-vertex paths are matched
    intro s hs hlen
    have ⟨hsW, hst⟩ := Finset.mem_filter.mp hs
    have h0 : fdPathAt hfd s 0 = s := fdPathAt_zero hfd hsW hst
    have h1 : fdPathAt hfd s 1 = fdPathEnd hfd s := by simp [fdPathEnd, hlen]
    have hm0 := hmate_path s hs 0 (by omega)
    have hm1 := hmate_path s hs 1 (by omega)
    simp only [h0, h1, hlen, pairIdx, show Even (2 : ℕ) from ⟨1, rfl⟩, ite_true] at hm0 hm1
    exact ⟨hm0, hm1⟩
  · -- (5) Exact fixed points in `W`
    intro x hxW
    by_cases hxP : x ∈ PathVerts
    · obtain ⟨s, hs, i, hi, rfl⟩ := hex_path x hxP
      have ⟨hsW, hst⟩ := Finset.mem_filter.mp hs
      rw [hmate_path s hs i hi]
      constructor
      · intro heq
        have hi_fix : pairIdx (fdPathLen hfd s) (flipPath s) i = i :=
          (fdPathAt_disjoint hfd hsW hst hsW hst (hpair_lt _ _ _ hi) hi heq).2
        obtain ⟨hodd, hival⟩ := (hpair_fix _ _ _ hi).mp hi_fix
        left
        refine ⟨s, hs, hodd, ?_⟩
        rw [hival]
        cases flipPath s
        · simp [fdPathAt_zero hfd hsW hst]
        · simp [fdPathEnd]
      · rintro (⟨s', hs', hodd', heq'⟩ | ⟨O, hO, heq'⟩)
        · have ⟨hs'W, hst'⟩ := Finset.mem_filter.mp hs'
          have hpos' := fdPathLen_pos hfd hs'W hst'
          have hidx' : ∃ j < fdPathLen hfd s',
              fdPathAt hfd s' j = if flipPath s' then fdPathEnd hfd s' else s' := by
            cases flipPath s'
            · exact ⟨0, by omega, fdPathAt_zero hfd hs'W hst'⟩
            · exact ⟨fdPathLen hfd s' - 1, by omega, rfl⟩
          obtain ⟨j, hj, hj_eq⟩ := hidx'
          obtain ⟨rfl, rfl⟩ := fdPathAt_disjoint hfd hsW hst hs'W hst' hi hj (heq'.trans hj_eq.symm)
          have hfix : pairIdx (fdPathLen hfd s) (flipPath s) i = i := by
            rw [hpair_fix _ _ _ hi]
            refine ⟨hodd', ?_⟩
            cases hfl : flipPath s
            · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at heq' ⊢
              exact (fdPathAt_disjoint hfd hsW hst hsW hst hi (by omega)
                (heq'.trans (fdPathAt_zero hfd hsW hst).symm)).2
            · simp only [hfl, ↓reduceIte] at heq' ⊢
              exact (fdPathAt_disjoint hfd hsW hst hsW hst hi (by omega) heq').2
          rw [hfix]
        · exfalso
          have hC := hO_sub_Cyc O (Finset.mem_filter.mp hO).1 _ (heq' ▸ hpick O (hO_ne O (Finset.mem_filter.mp hO).1))
          exact (Finset.mem_sdiff.mp hC).2 hxP
    · have hxC : x ∈ Cyc := Finset.mem_sdiff.mpr ⟨hxW, hxP⟩
      let O := (orbCyc ⟨x, hxC⟩).image Subtype.val
      have hO : O ∈ AllOrbs := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      set v₀ := baseO O hO
      have hv₀ : v₀.1 ∈ O := hpick O (hO_ne O hO)
      have hp := horb_param O hO v₀ hv₀
      have hxO : x ∈ O := Finset.mem_image_of_mem Subtype.val (horb_mem ⟨x, hxC⟩)
      obtain ⟨r, hr⟩ := hp.2.2.2.1 ⟨x, hxC⟩ |>.mp hxO
      have hxr : x = ((σ^[r.1]) v₀).1 := (congrArg Subtype.val hr).symm
      rw [hxr, hmate_cyc O hO r]
      constructor
      · intro heq
        have hr_fix : pairIdx O.card false r.1 = r.1 := by
          have := hp.2.2.1 ⟨pairIdx O.card false r.1, hpair_lt _ _ _ r.2⟩ r (Subtype.ext heq)
          exact congrArg Fin.val this
        obtain ⟨hodd, hr0⟩ := (hpair_fix _ _ _ r.2).mp hr_fix
        simp only [Bool.false_eq_true, ↓reduceIte] at hr0
        right
        exact ⟨O, Finset.mem_filter.mpr ⟨hO, hodd⟩, by simp [hr0, v₀, baseO]⟩
      · rintro (⟨s', hs', _, heq'⟩ | ⟨O', hO', heq'⟩)
        · exfalso
          have ⟨hs'W, hst'⟩ := Finset.mem_filter.mp hs'
          have hpos' := fdPathLen_pos hfd hs'W hst'
          have hmemP : ((σ^[r.1]) v₀).1 ∈ PathVerts := by
            rw [heq']
            cases flipPath s'
            · exact Finset.mem_biUnion.mpr ⟨s', hs', Finset.mem_image.mpr
                ⟨0, Finset.mem_range.mpr (by omega), fdPathAt_zero hfd hs'W hst'⟩⟩
            · exact Finset.mem_biUnion.mpr ⟨s', hs', Finset.mem_image.mpr
                ⟨fdPathLen hfd s' - 1, Finset.mem_range.mpr (by omega), rfl⟩⟩
          exact (Finset.mem_sdiff.mp hxC).2 (hxr ▸ hmemP)
        · have hO'A : O' ∈ AllOrbs := (Finset.mem_filter.mp hO').1
          have hO'odd : Odd O'.card := (Finset.mem_filter.mp hO').2
          have hOeq : O' = O := by
            by_contra hne
            exact Finset.disjoint_left.mp (hO_disj O' hO'A O hO hne)
              (heq' ▸ hpick O' (hO_ne O' hO'A)) (hxr ▸ hxO)
          subst hOeq
          have hr0 : r.1 = 0 := by
            have := hp.2.2.1 r ⟨0, hp.1⟩ (Subtype.ext (by simpa [v₀, baseO] using heq'))
            exact congrArg Fin.val this
          have hfix : pairIdx O.card false r.1 = r.1 :=
            (hpair_fix _ _ _ r.2).mpr ⟨hO'odd, by simpa using hr0⟩
          rw [hfix]

end FuncDigraphDecomp

/-- Involution matching inequality + tightness characterization on `G := J0` with barrier `SD`. -/
private lemma involution_matching_barrier {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (SD D : Finset V) (hDSD : D ⊆ SD)
    (mate : V → V) (hinv : Function.Involutive mate)
    (hDfix : ∀ x ∈ D, mate x = x)
    (hadj : ∀ x, mate x ≠ x → G.Adj x (mate x)) :
    let Grem := G.induce {w : V | w ∉ SD}
    let ExpOut := Finset.univ.filter (fun x : V => x ∉ SD ∧ mate x = x)
    let ExpSD := SD.filter (fun x : V => x ∉ D ∧ mate x = x)
    let MatchedSD := SD.filter (fun x : V => x ∉ D ∧ mate x ≠ x ∧ mate x ∉ SD)
    oddComponentsCount Grem + ExpSD.card ≤ ExpOut.card + (SD.card - D.card) ∧
    (oddComponentsCount Grem = ExpOut.card + (SD.card - D.card) →
      ExpSD.card = 0 ∧
      (∀ y ∈ SD, y ∉ D → mate y ≠ y ∧ mate y ∉ SD) ∧
      (∀ x ∈ ExpOut, ∀ hx : x ∉ SD,
        Odd (Grem.connectedComponentMk ⟨x, hx⟩).supp.ncard ∧
        (∀ w : {w : V // w ∉ SD}, Grem.connectedComponentMk w = Grem.connectedComponentMk ⟨x, hx⟩ →
          (mate w.1 = w.1 → w.1 = x) ∧ mate w.1 ∉ SD)) ∧
      (∀ w₁ w₂ : {w : V // w ∉ SD}, Grem.connectedComponentMk w₁ = Grem.connectedComponentMk w₂ →
        mate w₁.1 ∈ SD → mate w₂.1 ∈ SD → w₁ = w₂)) := by
  classical
  letI := ccFintype (G.induce {w : V | w ∉ SD})
  let Grem := G.induce {w : V | w ∉ SD}
  let ExpOut := Finset.univ.filter (fun x : V => x ∉ SD ∧ mate x = x)
  let ExpSD := SD.filter (fun x : V => x ∉ D ∧ mate x = x)
  let MatchedSD := SD.filter (fun x : V => x ∉ D ∧ mate x ≠ x ∧ mate x ∉ SD)
  let OddComps := Finset.univ.filter (fun c : Grem.ConnectedComponent => Odd c.supp.ncard)
  have hOdd_eq : oddComponentsCount Grem = OddComps.card := by
    unfold oddComponentsCount
    rw [← Set.ncard_coe_finset]
    congr 1; ext c; simp [OddComps]
  let Vc : Grem.ConnectedComponent → Finset {w : V // w ∉ SD} := fun c =>
    Finset.univ.filter (fun w => Grem.connectedComponentMk w = c)
  let Bad : Grem.ConnectedComponent → Finset {w : V // w ∉ SD} := fun c =>
    (Vc c).filter (fun w => mate w.1 = w.1 ∨ mate w.1 ∈ SD)
  have hBad_ge1 : ∀ c ∈ OddComps, 1 ≤ (Bad c).card := by
    intro c hc
    have hodd : Odd (Vc c).card := by
      have h1 : c.supp.ncard = (Vc c).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext w
        simp only [Finset.mem_coe, Vc, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.ConnectedComponent.mem_supp_iff]
      exact h1 ▸ (Finset.mem_filter.mp hc).2
    let Intc := (Vc c).filter (fun w => ¬ (mate w.1 = w.1 ∨ mate w.1 ∈ SD))
    have hInt_even : Even Intc.card := by
      -- `mate` restricts to a fixed-point-free involution on `Intc`
      have hmem : ∀ w ∈ Intc, ∃ h : mate w.1 ∉ SD, (⟨mate w.1, h⟩ : {w : V // w ∉ SD}) ∈ Intc := by
        intro w hw
        obtain ⟨hwV, hnot⟩ := Finset.mem_filter.mp hw
        push_neg at hnot
        refine ⟨hnot.2, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
        · simp only [Vc, Finset.mem_filter, Finset.mem_univ, true_and] at hwV ⊢
          have hadjw : Grem.Adj w ⟨mate w.1, hnot.2⟩ := hadj w.1 hnot.1
          exact (cc_adj hadjw).symm.trans hwV
        · push_neg
          exact ⟨fun h => hnot.1 (by rw [hinv w.1] at h; exact h.symm), by rw [hinv w.1]; exact w.2⟩
      -- Every fixed-point-free involution on a Finset implies even cardinality
      let f : {w : V // w ∉ SD} → {w : V // w ∉ SD} := fun w =>
        if h : w ∈ Intc then ⟨mate w.1, (hmem w h).1⟩ else w
      have hinv_f : ∀ w ∈ Intc, f (f w) = w := fun w hw => by
        simp only [f, dif_pos hw, dif_pos (hmem w hw).2]; exact Subtype.ext (hinv w.1)
      have hne_f : ∀ w ∈ Intc, f w ≠ w := fun w hw h => by
        simp only [f, dif_pos hw] at h
        exact ((Finset.mem_filter.mp hw).2) (Or.inl (congrArg Subtype.val h))
      -- Pair into Sym2 edges on `Intc`
      let P : Finset (Sym2 {w : V // w ∉ SD}) := Intc.image (fun w => s(w, f w))
      have h2P : 2 * P.card = Intc.card := by
        have hfib := Finset.card_eq_sum_card_fiberwise (f := fun w => s(w, f w)) (s := Intc) (t := P)
          (fun w hw => Finset.mem_image_of_mem _ hw)
        rw [hfib]
        have h2 : ∀ e ∈ P, (Intc.filter (fun w => s(w, f w) = e)).card = 2 := by
          intro e he
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
          have hset : Intc.filter (fun w => s(w, f w) = s(u, f u)) = {u, f u} := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hw, heq⟩
              have hmem_s : w ∈ s(u, f u) := heq ▸ Sym2.mem_mk_left w (f w)
              exact Sym2.mem_iff.mp hmem_s
            · rintro (rfl | rfl)
              · exact ⟨hu, rfl⟩
              · exact ⟨by simp only [f, dif_pos hu]; exact (hmem u hu).2,
                  by rw [hinv_f u hu, Sym2.eq_swap]⟩
          rw [hset, Finset.card_pair (hne_f u hu).symm]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
      exact ⟨P.card, by omega⟩
    have hsplit : (Bad c).card + Intc.card = (Vc c).card :=
      Finset.card_filter_add_card_filter_not _
    rcases hodd with ⟨a, ha⟩
    rcases hInt_even with ⟨b, hb⟩
    omega
  -- Union of `Bad c` over all `c ∈ OddComps` embeds into `ExpOut ∪ MatchedSD`
  let AllBad : Finset {w : V // w ∉ SD} := OddComps.biUnion Bad
  have hAllBad_card : AllBad.card = ∑ c ∈ OddComps, (Bad c).card := by
    refine Finset.card_biUnion fun c₁ _ c₂ _ hne => ?_
    change Disjoint (Bad c₁) (Bad c₂)
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2)
  have hAllBad_le : AllBad.card ≤ ExpOut.card + MatchedSD.card := by
    let B1 := AllBad.filter (fun w => mate w.1 = w.1)
    let B2 := AllBad.filter (fun w => mate w.1 ≠ w.1)
    have hsp : B1.card + B2.card = AllBad.card := Finset.card_filter_add_card_filter_not _
    have hB1 : B1.card ≤ ExpOut.card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
      intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, (Finset.mem_filter.mp hw).2⟩
    have hB2 : B2.card ≤ MatchedSD.card := by
      refine Finset.card_le_card_of_injOn (fun w => mate w.1) ?_ ?_
      · intro w hw
        obtain ⟨hwAll, hne⟩ := Finset.mem_filter.mp hw
        obtain ⟨c, _, hwBad⟩ := Finset.mem_biUnion.mp hwAll
        have hmSD : mate w.1 ∈ SD := (Finset.mem_filter.mp hwBad).2.resolve_left hne
        have hmND : mate w.1 ∉ D := fun h => hne (by have := hDfix (mate w.1) h; rw [hinv w.1] at this; exact this.symm)
        exact Finset.mem_filter.mpr ⟨hmSD, hmND, fun h => hne (by rw [hinv w.1] at h; exact h.symm),
          by rw [hinv w.1]; exact w.2⟩
      · intro w₁ _ w₂ _ heq
        change mate w₁.1 = mate w₂.1 at heq
        exact Subtype.ext (by rw [← hinv w₁.1, heq, hinv w₂.1])
    omega
  have hSD_split : ExpSD.card + MatchedSD.card ≤ SD.card - D.card := by
    have hdisj : Disjoint ExpSD MatchedSD := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact (Finset.mem_filter.mp h2).2.2.1 (Finset.mem_filter.mp h1).2.2
    have hsub : ExpSD ∪ MatchedSD ⊆ SD \ D := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h1).2.1⟩
      · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp h2).1, (Finset.mem_filter.mp h2).2.1⟩
    have hle := (Finset.card_union_of_disjoint hdisj).symm ▸ Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hDSD] at hle
    exact hle
  have hsum_ge : OddComps.card ≤ ∑ c ∈ OddComps, (Bad c).card := by
    calc OddComps.card = ∑ _c ∈ OddComps, (1 : ℕ) := by simp
      _ ≤ ∑ c ∈ OddComps, (Bad c).card := Finset.sum_le_sum hBad_ge1
  rw [← hAllBad_card] at hsum_ge
  have hDSD_le : D.card ≤ SD.card := Finset.card_le_card hDSD
  have hgoal_ineq : OddComps.card + ExpSD.card ≤ ExpOut.card + (SD.card - D.card) := by
    have h1 := hsum_ge
    have h2 := hAllBad_le
    have h3 := hSD_split
    omega
  refine ⟨by rw [hOdd_eq]; exact hgoal_ineq, ?_⟩
  intro heq
  have heq' : OddComps.card = ExpOut.card + (SD.card - D.card) := by
    rw [← hOdd_eq]
    convert heq using 2
  have h1 := hsum_ge
  have h2 := hAllBad_le
  have h3 := hSD_split
  have hExpSD0 : ExpSD.card = 0 := by omega
  have hMatched_eq : MatchedSD.card = SD.card - D.card := by omega
  have hAllBad_eq : AllBad.card = ExpOut.card + MatchedSD.card := by omega
  have hsum_eq : ∑ c ∈ OddComps, (Bad c).card = OddComps.card := by rw [← hAllBad_card]; omega
  have hBad_eq1 : ∀ c ∈ OddComps, (Bad c).card = 1 := by
    intro c hc
    by_contra hne1
    have hge2 : 2 ≤ (Bad c).card := by have := hBad_ge1 c hc; omega
    have hrest : (OddComps.erase c).card ≤ ∑ c' ∈ OddComps.erase c, (Bad c').card := by
      calc (OddComps.erase c).card = ∑ _c' ∈ OddComps.erase c, (1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun c' hc' => hBad_ge1 c' (Finset.mem_erase.mp hc').2
    have hsplit_s := Finset.add_sum_erase OddComps (fun c' => (Bad c').card) hc
    have hcard_er := Finset.card_erase_add_one hc
    omega
  refine ⟨hExpSD0, ?_, ?_, ?_⟩
  · -- Every `y ∈ SD \ D` is in `MatchedSD`
    have hsub : MatchedSD ⊆ SD \ D := fun y hy =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.1⟩
    have heq_set : MatchedSD = SD \ D := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_sdiff_of_subset hDSD]; omega)
    intro y hySD hyND
    have hyM : y ∈ MatchedSD := heq_set.symm ▸ Finset.mem_sdiff.mpr ⟨hySD, hyND⟩
    exact (Finset.mem_filter.mp hyM).2.2
  · -- Every `x ∈ ExpOut` lies in an odd component with `Bad c = {⟨x, hx⟩}`
    let B1 := AllBad.filter (fun w => mate w.1 = w.1)
    let B2 := AllBad.filter (fun w => mate w.1 ≠ w.1)
    have hsp : B1.card + B2.card = AllBad.card := Finset.card_filter_add_card_filter_not _
    have hB1_le : B1.card ≤ ExpOut.card :=
      Finset.card_le_card_of_injOn Subtype.val
        (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, (Finset.mem_filter.mp hw).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
    have hB2_le : B2.card ≤ MatchedSD.card := by
      refine Finset.card_le_card_of_injOn (fun w => mate w.1) ?_
        (fun w₁ _ w₂ _ heq => by
          change mate w₁.1 = mate w₂.1 at heq
          exact Subtype.ext (by rw [← hinv w₁.1, heq, hinv w₂.1]))
      intro w hw
      obtain ⟨hwAll, hne⟩ := Finset.mem_filter.mp hw
      obtain ⟨c, _, hwBad⟩ := Finset.mem_biUnion.mp hwAll
      have hmSD : mate w.1 ∈ SD := (Finset.mem_filter.mp hwBad).2.resolve_left hne
      have hmND : mate w.1 ∉ D := fun h => hne (by have := hDfix (mate w.1) h; rw [hinv w.1] at this; exact this.symm)
      exact Finset.mem_filter.mpr ⟨hmSD, hmND, fun h => hne (by rw [hinv w.1] at h; exact h.symm),
        by rw [hinv w.1]; exact w.2⟩
    have hB1_eq : B1.card = ExpOut.card := by omega
    have hB1_img : B1.image Subtype.val = ExpOut := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, (Finset.mem_filter.mp hw).2⟩
      · rw [Finset.card_image_of_injective _ Subtype.val_injective, hB1_eq]
    intro x hxExp hxNSD
    have hxB1 : (⟨x, hxNSD⟩ : {w : V // w ∉ SD}) ∈ B1 := by
      have : x ∈ B1.image Subtype.val := hB1_img.symm ▸ hxExp
      obtain ⟨w, hw, hwx⟩ := Finset.mem_image.mp this
      have hweq : w = ⟨x, hxNSD⟩ := Subtype.ext hwx
      exact hweq ▸ hw
    have hxAll : (⟨x, hxNSD⟩ : {w : V // w ∉ SD}) ∈ AllBad := (Finset.mem_filter.mp hxB1).1
    obtain ⟨c, hcOdd, hxBad⟩ := Finset.mem_biUnion.mp hxAll
    have hc_eq : Grem.connectedComponentMk ⟨x, hxNSD⟩ = c :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hxBad).1).2
    rw [hc_eq]
    refine ⟨(Finset.mem_filter.mp hcOdd).2, fun w hw_c => ?_⟩
    have hw_bad_eq : ∀ u ∈ Bad c, u = ⟨x, hxNSD⟩ := by
      intro u hu
      have hcard1 := hBad_eq1 c hcOdd
      have hsub := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hxBad⟩)
      by_contra hne
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton] at hsub
      omega
    constructor
    · intro hm
      have hwB : w ∈ Bad c := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_c⟩, Or.inl hm⟩
      exact congrArg Subtype.val (hw_bad_eq w hwB)
    · intro hmSD
      have hwB : w ∈ Bad c := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_c⟩, Or.inr hmSD⟩
      have hwx : w = ⟨x, hxNSD⟩ := hw_bad_eq w hwB
      rw [hwx] at hmSD
      have hxfix : mate x = x := (Finset.mem_filter.mp hxExp).2.2
      rw [hxfix] at hmSD
      exact hxNSD hmSD
  · -- At most one vertex in each component of `Grem` is matched to `SD`
    let B1 := AllBad.filter (fun w => mate w.1 = w.1)
    let B2 := AllBad.filter (fun w => mate w.1 ≠ w.1)
    have hsp : B1.card + B2.card = AllBad.card := Finset.card_filter_add_card_filter_not _
    have hB1_le : B1.card ≤ ExpOut.card :=
      Finset.card_le_card_of_injOn Subtype.val
        (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, (Finset.mem_filter.mp hw).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
    have hB2_inj : Set.InjOn (fun w : {w : V // w ∉ SD} => mate w.1) (B2 : Set _) :=
      fun w₁ _ w₂ _ heq => Subtype.ext (by change mate w₁.1 = mate w₂.1 at heq; rw [← hinv w₁.1, heq, hinv w₂.1])
    have hB2_sub : B2.image (fun w => mate w.1) ⊆ MatchedSD := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hwAll, hne⟩ := Finset.mem_filter.mp hw
      obtain ⟨c, _, hwBad⟩ := Finset.mem_biUnion.mp hwAll
      have hmSD : mate w.1 ∈ SD := (Finset.mem_filter.mp hwBad).2.resolve_left hne
      have hmND : mate w.1 ∉ D := fun h => hne (by have := hDfix (mate w.1) h; rw [hinv w.1] at this; exact this.symm)
      exact Finset.mem_filter.mpr ⟨hmSD, hmND, fun h => hne (by rw [hinv w.1] at h; exact h.symm),
        by rw [hinv w.1]; exact w.2⟩
    have hB2_le : B2.card ≤ MatchedSD.card :=
      (Finset.card_image_of_injOn hB2_inj).symm ▸ Finset.card_le_card hB2_sub
    have hB2_eq : B2.card = MatchedSD.card := by omega
    have hB2_img : B2.image (fun w => mate w.1) = MatchedSD :=
      Finset.eq_of_subset_of_card_le hB2_sub
        (by rw [Finset.card_image_of_injOn hB2_inj, hB2_eq])
    intro w₁ w₂ hcc h1SD h2SD
    have h1ne : mate w₁.1 ≠ w₁.1 := fun h => w₁.2 (h ▸ h1SD)
    have h1ND : mate w₁.1 ∉ D := fun h => h1ne (by have := hDfix (mate w₁.1) h; rw [hinv w₁.1] at this; exact this.symm)
    have h1M : mate w₁.1 ∈ MatchedSD := Finset.mem_filter.mpr
      ⟨h1SD, h1ND, fun h => h1ne (by rw [hinv w₁.1] at h; exact h.symm), by rw [hinv w₁.1]; exact w₁.2⟩
    obtain ⟨u, huB2, hum⟩ := Finset.mem_image.mp (hB2_img.symm ▸ h1M)
    have hu1 : u = w₁ := Subtype.ext (by rw [← hinv u.1, hum, hinv w₁.1])
    have hw1All : w₁ ∈ AllBad := hu1 ▸ (Finset.mem_filter.mp huB2).1
    obtain ⟨c, hcOdd, hw1Bad⟩ := Finset.mem_biUnion.mp hw1All
    have hc1 : Grem.connectedComponentMk w₁ = c :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hw1Bad).1).2
    have hw2Bad : w₂ ∈ Bad c := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcc.symm.trans hc1⟩, Or.inr h2SD⟩
    have hcard1 := hBad_eq1 c hcOdd
    by_contra hne
    have hsub := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hw2Bad, Finset.singleton_subset_iff.mpr hw1Bad⟩)
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm hne]), Finset.card_singleton] at hsub
    omega

/-- Role counting budget at `t ∈ F`:
given `GoodRoles ⊆ AllRoles` disjoint from `ExtArrows.image extRole`, and `ExtraBlocked ⊆ AllRoles`
disjoint from `ExtArrows.image extRole`, `SuppRoles`, and `GoodRoles`, we have
`L + ExtraBlocked.card + (GoodRoles.card - (SuppRoles ∩ GoodRoles).card) ≤ sent + 2 * (d + g)`. -/
private lemma sparse_role_budget (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {J F : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hJ : (J : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqJ : q ∉ J)
    (hTF : IsTriangleFree (compatGraph K J))
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    {S : Finset ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ))}
    (hS : ∀ e ∈ S, isSelectableArrow K {q} J F e.1 e.2.1 e.2.2)
    (ρ : RolesAssignment K {q} J F S)
    {t : Fin d → ℝ} (ht : t ∈ F)
    (GoodRoles ExtraBlocked : Finset (Role d))
    (hGoodSub : GoodRoles ⊆ (J ×ˢ ({false, true} : Finset Bool)).filter (fun r => hasRole K {q} J F t r))
    (hExtraSub : ExtraBlocked ⊆ (J ×ˢ ({false, true} : Finset Bool)).filter (fun r => hasRole K {q} J F t r))
    (hGoodDisjExt : ∀ e ∈ S, e.1 = t → ¬ isTwoVertexPath K {q} J F (ρ.termS e) e.2.2 e.2.1 →
      ρ.extRole e ∉ GoodRoles)
    (hExtraDisjExt : ∀ e ∈ S, e.1 = t → ¬ isTwoVertexPath K {q} J F (ρ.termS e) e.2.2 e.2.1 →
      ρ.extRole e ∉ ExtraBlocked)
    (hExtraDisjGood : Disjoint ExtraBlocked GoodRoles)
    (hExtraDisjSupp : ∀ e ∈ chargingArrows ρ, ρ.termS e = t →
      (∀ x, x ≠ e.2.2 → shiftArrow K {q} J F e.1 x e.2.1 → (x, false) ∉ ExtraBlocked) ∧
      (∀ z, z ≠ e.2.1 → shiftArrow K {q} J F e.1 e.2.2 z → (z, true) ∉ ExtraBlocked))
    (k : ℕ)
    (hGoodNet : k + (( (J ×ˢ ({false, true} : Finset Bool)).filter (fun r =>
        hasRole K {q} J F t r ∧
        ∃ e ∈ chargingArrows ρ, ρ.termS e = t ∧
          ((r.2 = false ∧ r.1 ≠ e.2.2 ∧ shiftArrow K {q} J F e.1 r.1 e.2.1) ∨
           (r.2 = true ∧ r.1 ≠ e.2.1 ∧ shiftArrow K {q} J F e.1 e.2.2 r.1))) ) ∩ GoodRoles).card ≤
      GoodRoles.card) :
    (S.filter (fun e => e.1 = t)).card + ExtraBlocked.card + k ≤
      sent ρ t + 2 * ((inactiveSet K {q} J t).card + uncharged ρ t) := by
  classical
  have hQ : (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K := by simpa using hq
  have hdis : Disjoint ({q} : Finset (Fin d → ℝ)) J := by simp [hqJ]
  have hdg := lemma_midpoint_digraph hd hK hQ hJ hdis hTF hF
  let W := activeSet K {q} J t
  let D := inactiveSet K {q} J t
  have hfd : FuncDigraph W (shiftArrow K {q} J F t) :=
    ⟨fun _ _ h => h.2.1, fun _ _ h => h.1, fun _ h => h.2.2.1 rfl,
     hdg.2.2.2.1 t ht, hdg.2.2.2.2.1 t ht⟩
  let AllRoles := (J ×ˢ ({false, true} : Finset Bool)).filter (fun r => hasRole K {q} J F t r)
  let SuppRoles := (J ×ˢ ({false, true} : Finset Bool)).filter (fun r =>
    hasRole K {q} J F t r ∧
    ∃ e ∈ chargingArrows ρ, ρ.termS e = t ∧
      ((r.2 = false ∧ r.1 ≠ e.2.2 ∧ shiftArrow K {q} J F e.1 r.1 e.2.1) ∨
       (r.2 = true ∧ r.1 ≠ e.2.1 ∧ shiftArrow K {q} J F e.1 e.2.2 r.1)))
  let St := S.filter (fun e => e.1 = t)
  let StChg := St.filter (fun e => isTwoVertexPath K {q} J F (ρ.termS e) e.2.2 e.2.1)
  let StExt := St.filter (fun e => ¬ isTwoVertexPath K {q} J F (ρ.termS e) e.2.2 e.2.1)
  have hSt_split : StChg.card + StExt.card = St.card := Finset.card_filter_add_card_filter_not _
  have hStChg_eq : StChg.card = sent ρ t := by
    unfold sent chargingArrows
    congr 1; ext e
    simp only [StChg, St, Finset.mem_filter]
    tauto
  -- (1) `AllRoles.card = 2 * D.card + 2 * numDirectedPaths K {q} J F t`
  have hAllRoles_card : AllRoles.card = 2 * D.card + 2 * numDirectedPaths K {q} J F t := by
    let R0 := AllRoles.filter (fun r => r.2 = false)
    let R1 := AllRoles.filter (fun r => r.2 = true)
    have hsp : R0.card + R1.card = AllRoles.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := AllRoles) (p := fun r : Role d => r.2 = false)
      have hR1eq : AllRoles.filter (fun r : Role d => ¬ r.2 = false) = R1 := by
        ext r; simp [R1]
      rwa [hR1eq] at h1
    have hR1 : R1.card = D.card + numDirectedPaths K {q} J F t := by
      have hdisj : Disjoint D (W.filter (fun i => isPathStart K {q} J F t i)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (activeSet_mem_iff.mp (Finset.mem_filter.mp hx2).1).2 hx1
      have hbij : R1.card = (D ∪ W.filter (fun i => isPathStart K {q} J F t i)).card := by
        refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
        · intro r hr
          obtain ⟨hrA, hrT⟩ := Finset.mem_filter.mp hr
          obtain ⟨_, hrole⟩ := Finset.mem_filter.mp hrA
          rw [hasRole, hrT] at hrole
          rcases hrole.2 with hD | hS
          · exact Finset.mem_union_left _ hD
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS.1, hS⟩)
        · intro r₁ h1 r₂ h2 heq
          exact Prod.ext heq ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
        · intro x hx
          refine ⟨(x, true), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨?_, by simp⟩, ?_, ?_⟩, rfl⟩, rfl⟩
          · rcases Finset.mem_union.mp hx with hD | hS
            · exact (inactive_light hD).1
            · exact (activeSet_mem_iff.mp (Finset.mem_filter.mp hS).1).1
          · rcases Finset.mem_union.mp hx with hD | hS
            · exact (inactive_light hD).1
            · exact (activeSet_mem_iff.mp (Finset.mem_filter.mp hS).1).1
          · rcases Finset.mem_union.mp hx with hD | hS
            · exact Or.inl hD
            · exact Or.inr (Finset.mem_filter.mp hS).2
      rw [hbij, Finset.card_union_of_disjoint hdisj]
      rfl
    have hR0 : R0.card = D.card + numDirectedPaths K {q} J F t := by
      have hdisj : Disjoint D (W.filter (fun i => isPathEnd K {q} J F t i)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (activeSet_mem_iff.mp (Finset.mem_filter.mp hx2).1).2 hx1
      have hbij : R0.card = (D ∪ W.filter (fun i => isPathEnd K {q} J F t i)).card := by
        refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
        · intro r hr
          obtain ⟨hrA, hrF⟩ := Finset.mem_filter.mp hr
          obtain ⟨_, hrole⟩ := Finset.mem_filter.mp hrA
          rw [hasRole, hrF] at hrole
          rcases hrole.2 with hD | hE
          · exact Finset.mem_union_left _ hD
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hE.1, hE⟩)
        · intro r₁ h1 r₂ h2 heq
          exact Prod.ext heq ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
        · intro x hx
          refine ⟨(x, false), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨?_, by simp⟩, ?_, ?_⟩, rfl⟩, rfl⟩
          · rcases Finset.mem_union.mp hx with hD | hE
            · exact (inactive_light hD).1
            · exact (activeSet_mem_iff.mp (Finset.mem_filter.mp hE).1).1
          · rcases Finset.mem_union.mp hx with hD | hE
            · exact (inactive_light hD).1
            · exact (activeSet_mem_iff.mp (Finset.mem_filter.mp hE).1).1
          · rcases Finset.mem_union.mp hx with hD | hE
            · exact Or.inl hD
            · exact Or.inr (Finset.mem_filter.mp hE).2
      rw [hbij, Finset.card_union_of_disjoint hdisj]
      have hend_eq : (W.filter (fun i => isPathEnd K {q} J F t i)).card =
          numDirectedPaths K {q} J F t := by
        have h1 : W.filter (fun i => isPathEnd K {q} J F t i) = fdEnds W (shiftArrow K {q} J F t) := by
          ext i; constructor
          · intro h; have hm := Finset.mem_filter.mp h
            exact Finset.mem_filter.mpr ⟨hm.1, hm.2.2⟩
          · intro h; have hm := Finset.mem_filter.mp h
            exact Finset.mem_filter.mpr ⟨hm.1, hm.1, hm.2⟩
        have h2 : W.filter (fun i => isPathStart K {q} J F t i) = fdStarts W (shiftArrow K {q} J F t) := by
          ext i; constructor
          · intro h; have hm := Finset.mem_filter.mp h
            exact Finset.mem_filter.mpr ⟨hm.1, hm.2.2⟩
          · intro h; have hm := Finset.mem_filter.mp h
            exact Finset.mem_filter.mpr ⟨hm.1, hm.1, hm.2⟩
        rw [h1, (fdPathEnd_bij hfd).1, ← h2]
        rfl
      rw [hend_eq]
    omega
  -- (2) `2 * received ρ t ≤ SuppRoles.card`
  have hSupp_ge : 2 * received ρ t ≤ SuppRoles.card := by
    let Arr := (chargingArrows ρ).filter (fun e => ρ.termS e = t)
    have hArr_card : Arr.card = received ρ t := rfl
    have hex_flank : ∀ e ∈ Arr,
        (∃ x, x ≠ e.2.2 ∧ shiftArrow K {q} J F e.1 x e.2.1) ∧
        (∃ z, z ≠ e.2.1 ∧ shiftArrow K {q} J F e.1 e.2.2 z) := fun e he => by
      have heS := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
      exact ⟨(hS e heS).2.2.1, (hS e heS).2.2.2⟩
    let mkSupp : ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) × Bool → Role d := fun p =>
      if h : p.1 ∈ Arr then
        if p.2 then (Classical.choose (hex_flank p.1 h).2, true)
        else (Classical.choose (hex_flank p.1 h).1, false)
      else (0, false)
    have hle : (Arr ×ˢ ({false, true} : Finset Bool)).card ≤ SuppRoles.card := by
      refine Finset.card_le_card_of_injOn mkSupp ?_ ?_
      · intro p hp
        obtain ⟨heA, _⟩ := Finset.mem_product.mp hp
        obtain ⟨heC, het⟩ := Finset.mem_filter.mp heA
        obtain ⟨heS, h2v⟩ := Finset.mem_filter.mp heC
        have hsupp := ρ.supp_spec p.1 heS h2v
        simp only [mkSupp, dif_pos heA]
        cases hp2 : p.2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hx := Classical.choose_spec (hex_flank p.1 heA).1
          have hrole := (hsupp.1 _ hx.1 hx.2).1
          rw [het] at hrole
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hrole.1, by simp⟩, hrole,
            p.1, heC, het, Or.inl ⟨rfl, hx.1, hx.2⟩⟩
        · simp only [↓reduceIte]
          have hz := Classical.choose_spec (hex_flank p.1 heA).2
          have hrole := (hsupp.2 _ hz.1 hz.2).1
          rw [het] at hrole
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hrole.1, by simp⟩, hrole,
            p.1, heC, het, Or.inr ⟨rfl, hz.1, hz.2⟩⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        obtain ⟨h1A, _⟩ := Finset.mem_product.mp hp₁
        obtain ⟨h2A, _⟩ := Finset.mem_product.mp hp₂
        obtain ⟨h1C, h1t⟩ := Finset.mem_filter.mp h1A
        obtain ⟨h2C, h2t⟩ := Finset.mem_filter.mp h2A
        obtain ⟨h1S, h12v⟩ := Finset.mem_filter.mp h1C
        obtain ⟨h2S, h22v⟩ := Finset.mem_filter.mp h2C
        simp only [mkSupp, dif_pos h1A, dif_pos h2A] at heq
        cases hb1 : p₁.2 <;> cases hb2 : p₂.2
        · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true] at heq
          have hx1 := Classical.choose_spec (hex_flank p₁.1 h1A).1
          have hx2 := Classical.choose_spec (hex_flank p₂.1 h2A).1
          have he12 := (ρ.supp_disj_ext t ht).2 p₁.1 h1S p₂.1 h2S h1t h2t
            (h1t ▸ h12v) (h2t ▸ h22v)
            (Or.inl ⟨_, hx1.1, heq ▸ hx2.1, hx1.2, heq ▸ hx2.2⟩)
          exact Prod.ext he12 (hb1.trans hb2.symm)
        · simp [hb1, hb2] at heq
        · simp [hb1, hb2] at heq
        · simp only [hb1, hb2, ↓reduceIte, Prod.mk.injEq, and_true] at heq
          have hz1 := Classical.choose_spec (hex_flank p₁.1 h1A).2
          have hz2 := Classical.choose_spec (hex_flank p₂.1 h2A).2
          have he12 := (ρ.supp_disj_ext t ht).2 p₁.1 h1S p₂.1 h2S h1t h2t
            (h1t ▸ h12v) (h2t ▸ h22v)
            (Or.inr ⟨_, hz1.1, heq ▸ hz2.1, hz1.2, heq ▸ hz2.2⟩)
          exact Prod.ext he12 (hb1.trans hb2.symm)
    rw [Finset.card_product, hArr_card] at hle
    have h2 : ({false, true} : Finset Bool).card = 2 := by decide
    rw [h2, mul_comm] at hle
    exact hle
  -- (3) `ExtImg := StExt.image ρ.extRole` has card `StExt.card` and is disjoint from `SuppRoles ∪ GoodRoles` and `ExtraBlocked`
  let ExtImg := StExt.image ρ.extRole
  have hExt_card : ExtImg.card = StExt.card := by
    refine Finset.card_image_of_injOn fun e₁ h1 e₂ h2 heq => ?_
    obtain ⟨h1St, h1nc⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2St, h2nc⟩ := Finset.mem_filter.mp h2
    obtain ⟨h1S, h1t⟩ := Finset.mem_filter.mp h1St
    obtain ⟨h2S, h2t⟩ := Finset.mem_filter.mp h2St
    exact ρ.ext_inj e₁ h1S e₂ h2S (h1t.trans h2t.symm) h1nc h2nc heq
  have hExt_sub : ExtImg ⊆ AllRoles := by
    intro r hr
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨heSt, henc⟩ := Finset.mem_filter.mp he
    obtain ⟨heS, het⟩ := Finset.mem_filter.mp heSt
    have hex := ρ.ext_spec e heS henc
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hex.1, by cases (ρ.extRole e).2 <;> simp⟩,
      het ▸ hex.2.2.2.1⟩
  have hSupp_sub : SuppRoles ⊆ AllRoles := fun r hr =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2.1⟩
  have hDisj_Ext_Supp : Disjoint ExtImg SuppRoles := by
    rw [Finset.disjoint_left]
    intro r hrE hrS
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hrE
    obtain ⟨he₁St, he₁nc⟩ := Finset.mem_filter.mp he₁
    obtain ⟨he₁S, he₁t⟩ := Finset.mem_filter.mp he₁St
    obtain ⟨_, _, e₂, he₂C, he₂t, hfl⟩ := Finset.mem_filter.mp hrS
    obtain ⟨he₂S, he₂2v⟩ := Finset.mem_filter.mp he₂C
    have hd := (ρ.supp_disj_ext t ht).1 e₁ he₁S he₁t he₁nc e₂ he₂S he₂t (he₂t ▸ he₂2v)
    rcases hfl with ⟨hb, hne, harr⟩ | ⟨hb, hne, harr⟩
    · exact hd.1 _ hne harr (Prod.ext rfl hb)
    · exact hd.2 _ hne harr (Prod.ext rfl hb)
  have hDisj_Ext_Good : Disjoint ExtImg GoodRoles := by
    rw [Finset.disjoint_left]
    intro r hrE hrG
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hrE
    obtain ⟨heSt, henc⟩ := Finset.mem_filter.mp he
    obtain ⟨heS, het⟩ := Finset.mem_filter.mp heSt
    exact hGoodDisjExt e heS het henc hrG
  have hDisj_Ext_Extra : Disjoint ExtImg ExtraBlocked := by
    rw [Finset.disjoint_left]
    intro r hrE hrX
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hrE
    obtain ⟨heSt, henc⟩ := Finset.mem_filter.mp he
    obtain ⟨heS, het⟩ := Finset.mem_filter.mp heSt
    exact hExtraDisjExt e heS het henc hrX
  have hDisj_Extra_Supp : Disjoint ExtraBlocked SuppRoles := by
    rw [Finset.disjoint_left]
    intro r hrX hrS
    obtain ⟨_, _, e, heC, het, hfl⟩ := Finset.mem_filter.mp hrS
    rcases hfl with ⟨hb, hne, harr⟩ | ⟨hb, hne, harr⟩
    · exact (hExtraDisjSupp e heC het).1 r.1 hne harr (by cases r; simp at hb; subst hb; exact hrX)
    · exact (hExtraDisjSupp e heC het).2 r.1 hne harr (by cases r; simp at hb; subst hb; exact hrX)
  -- Combine cardinalities: `ExtImg`, `ExtraBlocked`, and `SuppRoles ∪ GoodRoles` are pairwise disjoint in `AllRoles`!
  have hTot : ExtImg.card + ExtraBlocked.card + (SuppRoles ∪ GoodRoles).card ≤ AllRoles.card := by
    have hdis1 : Disjoint ExtImg (ExtraBlocked ∪ (SuppRoles ∪ GoodRoles)) :=
      Finset.disjoint_union_right.mpr ⟨hDisj_Ext_Extra,
        Finset.disjoint_union_right.mpr ⟨hDisj_Ext_Supp, hDisj_Ext_Good⟩⟩
    have hdis2 : Disjoint ExtraBlocked (SuppRoles ∪ GoodRoles) :=
      Finset.disjoint_union_right.mpr ⟨hDisj_Extra_Supp, hExtraDisjGood⟩
    have hsub : ExtImg ∪ (ExtraBlocked ∪ (SuppRoles ∪ GoodRoles)) ⊆ AllRoles :=
      Finset.union_subset hExt_sub (Finset.union_subset hExtraSub
        (Finset.union_subset hSupp_sub hGoodSub))
    calc ExtImg.card + ExtraBlocked.card + (SuppRoles ∪ GoodRoles).card
        = ExtImg.card + (ExtraBlocked ∪ (SuppRoles ∪ GoodRoles)).card := by
          rw [Finset.card_union_of_disjoint hdis2, add_assoc]
      _ = (ExtImg ∪ (ExtraBlocked ∪ (SuppRoles ∪ GoodRoles))).card :=
          (Finset.card_union_of_disjoint hdis1).symm
      _ ≤ AllRoles.card := Finset.card_le_card hsub
  have hui := Finset.card_union_add_card_inter SuppRoles GoodRoles
  have hrec_le := received_le_paths ρ (hdg.2.2.2.2.1 t ht)
  have hunch_def : uncharged ρ t = numDirectedPaths K {q} J F t - received ρ t := rfl
  have hGoodNet' : k + (SuppRoles ∩ GoodRoles).card ≤ GoodRoles.card := by
    convert hGoodNet using 2
  change St.card + ExtraBlocked.card + k ≤ sent ρ t + 2 * (D.card + uncharged ρ t)
  omega

/-- Pivotal-crossing double-counting on `Good`:
for any tight involution matching `mate` on `J0` with barrier `SD = B ∪ D ∪ XD` keeping every
arriving charged pair matched, with no `mate`-edge inside `SD` and no `mate`-edge between `SD`
and `U_O`, the number of suppressed roles in `Good` is at most the number of charged-path roles
in `Good`, hence `|(GoodRoles \ SuppRoles)| ≥ |UnchargedPathRoles ∩ GoodRoles|`! -/
private lemma pivotal_good_net_bound (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {J F : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hJ : (J : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqJ : q ∉ J)
    (hTF : IsTriangleFree (compatGraph K J))
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    {useLJ : Bool} {B X : Finset J}
    (hDisjBX : Disjoint B X)
    (ρ : RolesAssignment K {q} J F (selectedArrows K q J F B X))
    {t : Fin d → ℝ} (ht : t ∈ F)
    (SD : Finset J)
    (hSD_sub : ∀ x : J, x ∈ SD → x ∈ B ∨ x.1 ∈ inactiveSet K {q} J t ∨ x ∈ X)
    (hBSD : B ⊆ SD)
    (hDSD : ∀ x : J, x.1 ∈ inactiveSet K {q} J t → x ∈ SD)
    (U_O : ((if useLJ then supportedUnblockedGraph K q J else unblockedGraph K {q} J).induce
      {w : J | w ∉ SD}).ConnectedComponent)
    -- Properties of arriving charged pairs from tightness:
    (hChg_not_SD : ∀ e ∈ chargingArrows ρ, ρ.termS e = t →
      ∀ (h1 : e.2.2 ∈ J) (h2 : e.2.1 ∈ J), ¬ ((⟨e.2.2, h1⟩ : J) ∈ SD ∧ (⟨e.2.1, h2⟩ : J) ∈ SD))
    (hChg_not_UO : ∀ e ∈ chargingArrows ρ, ρ.termS e = t →
      ∀ (h1 : e.2.2 ∈ J) (h2 : e.2.1 ∈ J),
        (⟨e.2.2, h1⟩ : J) ∈ SD → (h2n : (⟨e.2.1, h2⟩ : J) ∉ SD) →
          ((if useLJ then supportedUnblockedGraph K q J else unblockedGraph K {q} J).induce
            {w : J | w ∉ SD}).connectedComponentMk ⟨⟨e.2.1, h2⟩, h2n⟩ ≠ U_O)
    (hChg_not_UO' : ∀ e ∈ chargingArrows ρ, ρ.termS e = t →
      ∀ (h1 : e.2.2 ∈ J) (h2 : e.2.1 ∈ J),
        (⟨e.2.1, h2⟩ : J) ∈ SD → (h1n : (⟨e.2.2, h1⟩ : J) ∉ SD) →
          ((if useLJ then supportedUnblockedGraph K q J else unblockedGraph K {q} J).induce
            {w : J | w ∉ SD}).connectedComponentMk ⟨⟨e.2.2, h1⟩, h1n⟩ ≠ U_O)
    (UnchGood : Finset (Role d))
    (hUnchGood : ∀ r ∈ UnchGood,
      hasRole K {q} J F t r ∧
      (∃ (hrJ : r.1 ∈ J) (hrN : (⟨r.1, hrJ⟩ : J) ∉ SD),
        ((if useLJ then supportedUnblockedGraph K q J else unblockedGraph K {q} J).induce
          {w : J | w ∉ SD}).connectedComponentMk ⟨⟨r.1, hrJ⟩, hrN⟩ ≠ U_O) ∧
      (¬ ∃ e ∈ chargingArrows ρ, ρ.termS e = t ∧
        ((r.2 = true ∧ r.1 = e.2.2) ∨ (r.2 = false ∧ r.1 = e.2.1)))) :
    let J0 := if useLJ then supportedUnblockedGraph K q J else unblockedGraph K {q} J
    let Grem := J0.induce {w : J | w ∉ SD}
    let GoodVerts : Finset (Fin d → ℝ) := J.filter (fun x =>
      ∃ (hx : x ∈ J) (hxN : (⟨x, hx⟩ : J) ∉ SD), Grem.connectedComponentMk ⟨⟨x, hx⟩, hxN⟩ ≠ U_O)
    let GoodRoles := ((J ×ˢ ({false, true} : Finset Bool)).filter (fun r => hasRole K {q} J F t r)).filter
      (fun r => r.1 ∈ GoodVerts)
    let SuppRoles := (J ×ˢ ({false, true} : Finset Bool)).filter (fun r =>
      hasRole K {q} J F t r ∧
      ∃ e ∈ chargingArrows ρ, ρ.termS e = t ∧
        ((r.2 = false ∧ r.1 ≠ e.2.2 ∧ shiftArrow K {q} J F e.1 r.1 e.2.1) ∨
         (r.2 = true ∧ r.1 ≠ e.2.1 ∧ shiftArrow K {q} J F e.1 e.2.2 r.1)))
    UnchGood.card + (SuppRoles ∩ GoodRoles).card ≤ GoodRoles.card := by
  classical
  have hQ : (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K := by simpa using hq
  have hdis : Disjoint ({q} : Finset (Fin d → ℝ)) J := by simp [hqJ]
  have hdg := lemma_midpoint_digraph hd hK hQ hJ hdis hTF hF
  let J0 := if useLJ then supportedUnblockedGraph K q J else unblockedGraph K {q} J
  let Grem := J0.induce {w : J | w ∉ SD}
  let GoodVerts : Finset (Fin d → ℝ) := J.filter (fun x =>
    ∃ (hx : x ∈ J) (hxN : (⟨x, hx⟩ : J) ∉ SD), Grem.connectedComponentMk ⟨⟨x, hx⟩, hxN⟩ ≠ U_O)
  let GoodRoles := ((J ×ˢ ({false, true} : Finset Bool)).filter (fun r => hasRole K {q} J F t r)).filter
    (fun r => r.1 ∈ GoodVerts)
  let SuppRoles := (J ×ˢ ({false, true} : Finset Bool)).filter (fun r =>
    hasRole K {q} J F t r ∧
    ∃ e ∈ chargingArrows ρ, ρ.termS e = t ∧
      ((r.2 = false ∧ r.1 ≠ e.2.2 ∧ shiftArrow K {q} J F e.1 r.1 e.2.1) ∨
       (r.2 = true ∧ r.1 ≠ e.2.1 ∧ shiftArrow K {q} J F e.1 e.2.2 r.1)))
  let Arr := (chargingArrows ρ).filter (fun e => ρ.termS e = t)
  let ChgGood := GoodRoles.filter (fun r =>
    ∃ e ∈ Arr, (r.2 = true ∧ r.1 = e.2.2) ∨ (r.2 = false ∧ r.1 = e.2.1))
  -- (1) `UnchGood ⊆ GoodRoles \ ChgGood`
  have hUnch_sub : UnchGood ⊆ GoodRoles \ ChgGood := by
    intro r hr
    obtain ⟨hrole, ⟨hrJ, hrN, hrU⟩, hnot⟩ := hUnchGood r hr
    have hrGV : r.1 ∈ GoodVerts := Finset.mem_filter.mpr ⟨hrJ, hrJ, hrN, hrU⟩
    have hrGR : r ∈ GoodRoles := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hrJ, by cases r.2 <;> simp⟩, hrole⟩, hrGV⟩
    refine Finset.mem_sdiff.mpr ⟨hrGR, fun hC => ?_⟩
    obtain ⟨_, e, heA, hmatch⟩ := Finset.mem_filter.mp hC
    obtain ⟨heC, het⟩ := Finset.mem_filter.mp heA
    exact hnot ⟨e, heC, het, hmatch⟩
  -- (2) Key inequality: `(SuppRoles ∩ GoodRoles).card ≤ ChgGood.card`!
  -- Count both sides as sums over `e ∈ Arr`!
  have hH_to_J0 : ∀ x y : J, (unblockedGraph K {q} J).Adj x y → J0.Adj x y := by
    intro x y hxy
    cases useLJ
    · exact hxy
    · exact Or.inl ⟨hxy.1, hxy.2 q (Finset.mem_singleton_self q)⟩
  -- For each `e ∈ Arr`, let `suppOf e` be the roles in `SuppRoles ∩ GoodRoles` suppressed by `e`,
  -- and `chgOf e` be the roles in `ChgGood` contributed by `e`.
  let suppOf : ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) → Finset (Role d) := fun e =>
    (SuppRoles ∩ GoodRoles).filter (fun r =>
      (r.2 = false ∧ r.1 ≠ e.2.2 ∧ shiftArrow K {q} J F e.1 r.1 e.2.1) ∨
      (r.2 = true ∧ r.1 ≠ e.2.1 ∧ shiftArrow K {q} J F e.1 e.2.2 r.1))
  let chgOf : ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) → Finset (Role d) := fun e =>
    ChgGood.filter (fun r => (r.2 = true ∧ r.1 = e.2.2) ∨ (r.2 = false ∧ r.1 = e.2.1))
  -- For each `e ∈ Arr`, `(suppOf e).card ≤ (chgOf e).card`!
  have hper_e : ∀ e ∈ Arr, (suppOf e).card ≤ (chgOf e).card := by
    intro e heA
    obtain ⟨heC, het⟩ := Finset.mem_filter.mp heA
    obtain ⟨heS, h2v⟩ := Finset.mem_filter.mp heC
    have h2vt : isTwoVertexPath K {q} J F t e.2.2 e.2.1 := het ▸ h2v
    have hbW : e.2.2 ∈ activeSet K {q} J t := h2vt.1.2.1
    have haW : e.2.1 ∈ activeSet K {q} J t := h2vt.1.1
    have hbJ : e.2.2 ∈ J := (activeSet_mem_iff.mp hbW).1
    have haJ : e.2.1 ∈ J := (activeSet_mem_iff.mp haW).1
    have hbND : e.2.2 ∉ inactiveSet K {q} J t := (activeSet_mem_iff.mp hbW).2
    have haND : e.2.1 ∉ inactiveSet K {q} J t := (activeSet_mem_iff.mp haW).2
    -- Extract the originating odd cycle `f` and index `r₀` from `heS : e ∈ selectedArrows`
    obtain ⟨_, hsel, _, k, f, r₀, hfcyc, hfarr, he1, he2, hkept⟩ := Finset.mem_filter.mp heS
    have hfr0 : f r₀ = ⟨e.2.1, haJ⟩ := Subtype.ext he1.symm
    have hfr1 : f (finSucc r₀) = ⟨e.2.2, hbJ⟩ := Subtype.ext he2.symm
    have haNX : (⟨e.2.1, haJ⟩ : J) ∉ X := hfr0 ▸ hkept.1
    have hbNX : (⟨e.2.2, hbJ⟩ : J) ∉ X := hfr1 ▸ hkept.2.1
    -- Unique flanks `x_fl = (f (finPred r₀)).1` and `z_fl = (f (finSucc (finSucc r₀))).1`
    have he1F : e.1 ∈ F := hsel.1
    have hx_arr : shiftArrow K {q} J F e.1 (f (finPred r₀)).1 e.2.1 := by
      have h := hfarr (finPred r₀)
      rw [finSucc_finPred_eq hfcyc.2.1 r₀, ← he1] at h
      exact h
    have hz_arr : shiftArrow K {q} J F e.1 e.2.2 (f (finSucc (finSucc r₀))).1 := by
      have := hfarr (finSucc r₀)
      rw [← he2] at this; exact this
    have hsupp_sub : suppOf e ⊆ {((f (finPred r₀)).1, false), ((f (finSucc (finSucc r₀))).1, true)} := by
      intro r hr
      obtain ⟨_, hfl⟩ := Finset.mem_filter.mp hr
      rcases hfl with ⟨hb, _, harr⟩ | ⟨hb, _, harr⟩
      · have hxeq : r.1 = (f (finPred r₀)).1 := hdg.2.2.2.1 e.1 he1F e.2.1 r.1 _ harr hx_arr
        exact Finset.mem_insert.mpr (Or.inl (Prod.ext hxeq hb))
      · have hzeq : r.1 = (f (finSucc (finSucc r₀))).1 := hdg.2.2.2.2.1 e.1 he1F e.2.2 r.1 _ harr hz_arr
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext hzeq hb)))
    -- Both `(e.2.2, true)` and `(e.2.1, false)` have roles at `t`
    have hrole_b : hasRole K {q} J F t (e.2.2, true) := ⟨hbJ, Or.inr ⟨hbW, h2vt.2.1⟩⟩
    have hrole_a : hasRole K {q} J F t (e.2.1, false) := ⟨haJ, Or.inr ⟨haW, h2vt.2.2⟩⟩
    have hmem_chg_b : e.2.2 ∈ GoodVerts → (e.2.2, true) ∈ chgOf e := fun hbg =>
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbJ, by simp⟩, hrole_b⟩, hbg⟩,
        e, heA, Or.inl ⟨rfl, rfl⟩⟩, Or.inl ⟨rfl, rfl⟩⟩
    have hmem_chg_a : e.2.1 ∈ GoodVerts → (e.2.1, false) ∈ chgOf e := fun hag =>
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haJ, by simp⟩, hrole_a⟩, hag⟩,
        e, heA, Or.inr ⟨rfl, rfl⟩⟩, Or.inr ⟨rfl, rfl⟩⟩
    -- Helper: adjacency of `x_fl` to `a` and `b` to `z_fl` in `J0`
    have hadj_xa : J0.Adj (f (finPred r₀)) ⟨e.2.1, haJ⟩ := by
      have h : (unblockedGraph K {q} J).Adj (f (finPred r₀)) ⟨e.2.1, haJ⟩ :=
        hdg.2.2.2.2.2 e.1 he1F _ _ hx_arr
      exact hH_to_J0 _ _ h
    have hadj_bz : J0.Adj ⟨e.2.2, hbJ⟩ (f (finSucc (finSucc r₀))) := by
      have h : (unblockedGraph K {q} J).Adj ⟨e.2.2, hbJ⟩ (f (finSucc (finSucc r₀))) :=
        hdg.2.2.2.2.2 e.1 he1F _ _ hz_arr
      exact hH_to_J0 _ _ h
    have hadj_ab : J0.Adj ⟨e.2.1, haJ⟩ ⟨e.2.2, hbJ⟩ := by
      have h : (unblockedGraph K {q} J).Adj ⟨e.2.2, hbJ⟩ ⟨e.2.1, haJ⟩ :=
        hdg.2.2.2.2.2 t ht _ _ h2vt.1
      exact (hH_to_J0 _ _ h).symm
    -- Now case split on whether `a` and `b` are in `SD`!
    by_cases haSD : (⟨e.2.1, haJ⟩ : J) ∈ SD
    · -- `a ∈ SD`, so `b ∉ SD` (by `hChg_not_SD`), `b ∈ GoodVerts` (by `hChg_not_UO'`),
      -- and `a ∈ B`, `b ∉ B`, so `z_fl ∈ B ⊆ SD` (by `hkept.2.2.1`!), so `suppOf e ⊆ {(x_fl, false)}`!
      have hbNSD : (⟨e.2.2, hbJ⟩ : J) ∉ SD := fun hbSD => hChg_not_SD e heC het hbJ haJ ⟨hbSD, haSD⟩
      have hbUO := hChg_not_UO' e heC het hbJ haJ haSD hbNSD
      have hbGood : e.2.2 ∈ GoodVerts := Finset.mem_filter.mpr ⟨hbJ, hbJ, hbNSD, hbUO⟩
      have haB : (⟨e.2.1, haJ⟩ : J) ∈ B := by
        rcases hSD_sub ⟨e.2.1, haJ⟩ haSD with hB | hD | hX
        · exact hB
        · exact False.elim (haND hD)
        · exact False.elim (haNX hX)
      have hbNB : (⟨e.2.2, hbJ⟩ : J) ∉ B := fun hbB => hbNSD (hBSD hbB)
      have hzB : f (finSucc (finSucc r₀)) ∈ B := by
        by_contra hzNB
        exact hkept.2.2.1 ⟨hfr0.symm ▸ haB, hfr1.symm ▸ hbNB, hzNB⟩
      have hzSD : f (finSucc (finSucc r₀)) ∈ SD := hBSD hzB
      have hsupp1 : suppOf e ⊆ {((f (finPred r₀)).1, false)} := by
        intro r hr
        rcases Finset.mem_insert.mp (hsupp_sub hr) with h1 | h2
        · exact Finset.mem_singleton.mpr h1
        · exfalso
          have hreq := Finset.mem_singleton.mp h2
          have hrGV : r.1 ∈ GoodVerts := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hr).1).2).2
          obtain ⟨_, hrJ, hrN, _⟩ := Finset.mem_filter.mp hrGV
          have hfeq : (⟨r.1, hrJ⟩ : J) = f (finSucc (finSucc r₀)) :=
            Subtype.ext (congrArg Prod.fst hreq)
          exact hrN (hfeq ▸ hzSD)
      calc (suppOf e).card ≤ ({((f (finPred r₀)).1, false)} : Finset (Role d)).card := Finset.card_le_card hsupp1
        _ = 1 := Finset.card_singleton _
        _ ≤ (chgOf e).card := Finset.one_le_card.mpr ⟨(e.2.2, true), hmem_chg_b hbGood⟩
    · by_cases hbSD : (⟨e.2.2, hbJ⟩ : J) ∈ SD
      · -- Symmetric: `b ∈ SD`, `a ∉ SD`, `a ∈ GoodVerts`, `b ∈ B`, `a ∉ B`, so `x_fl ∈ B ⊆ SD`!
        have haUO := hChg_not_UO e heC het hbJ haJ hbSD haSD
        have haGood : e.2.1 ∈ GoodVerts := Finset.mem_filter.mpr ⟨haJ, haJ, haSD, haUO⟩
        have hbB : (⟨e.2.2, hbJ⟩ : J) ∈ B := by
          rcases hSD_sub ⟨e.2.2, hbJ⟩ hbSD with hB | hD | hX
          · exact hB
          · exact False.elim (hbND hD)
          · exact False.elim (hbNX hX)
        have haNB : (⟨e.2.1, haJ⟩ : J) ∉ B := fun haB => haSD (hBSD haB)
        have hxB : f (finPred r₀) ∈ B := by
          by_contra hxNB
          exact hkept.2.2.2 ⟨hfr1.symm ▸ hbB, hfr0.symm ▸ haNB, hxNB⟩
        have hxSD : f (finPred r₀) ∈ SD := hBSD hxB
        have hsupp1 : suppOf e ⊆ {((f (finSucc (finSucc r₀))).1, true)} := by
          intro r hr
          rcases Finset.mem_insert.mp (hsupp_sub hr) with h1 | h2
          · exfalso
            have hrGV : r.1 ∈ GoodVerts := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hr).1).2).2
            obtain ⟨_, hrJ, hrN, _⟩ := Finset.mem_filter.mp hrGV
            have hfeq : (⟨r.1, hrJ⟩ : J) = f (finPred r₀) :=
              Subtype.ext (congrArg Prod.fst h1)
            exact hrN (hfeq ▸ hxSD)
          · exact h2
        calc (suppOf e).card ≤ ({((f (finSucc (finSucc r₀))).1, true)} : Finset (Role d)).card := Finset.card_le_card hsupp1
          _ = 1 := Finset.card_singleton _
          _ ≤ (chgOf e).card := Finset.one_le_card.mpr ⟨(e.2.1, false), hmem_chg_a haGood⟩
      · -- Neither `a` nor `b` in `SD`: they lie in the same component of `Grem`!
        have hcc_ab : Grem.connectedComponentMk ⟨⟨e.2.1, haJ⟩, haSD⟩ =
            Grem.connectedComponentMk ⟨⟨e.2.2, hbJ⟩, hbSD⟩ :=
          cc_adj hadj_ab
        by_cases hUO : Grem.connectedComponentMk ⟨⟨e.2.1, haJ⟩, haSD⟩ = U_O
        · -- Both in `U_O`: neither `x_fl` nor `z_fl` can be in `GoodVerts`!
          have hsupp0 : suppOf e = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro r hr
            have hrGV : r.1 ∈ GoodVerts := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hr).1).2).2
            obtain ⟨_, hrJ, hrN, hrU⟩ := Finset.mem_filter.mp hrGV
            rcases Finset.mem_insert.mp (hsupp_sub hr) with h1 | h2
            · have hfeq : (⟨r.1, hrJ⟩ : J) = f (finPred r₀) := Subtype.ext (congrArg Prod.fst h1)
              have hadj' : Grem.Adj ⟨⟨r.1, hrJ⟩, hrN⟩ ⟨⟨e.2.1, haJ⟩, haSD⟩ := by
                show J0.Adj ⟨r.1, hrJ⟩ ⟨e.2.1, haJ⟩; rw [hfeq]; exact hadj_xa
              exact hrU ((cc_adj hadj').trans hUO)
            · have hfeq : (⟨r.1, hrJ⟩ : J) = f (finSucc (finSucc r₀)) :=
                Subtype.ext (congrArg Prod.fst (Finset.mem_singleton.mp h2))
              have hadj' : Grem.Adj ⟨⟨e.2.2, hbJ⟩, hbSD⟩ ⟨⟨r.1, hrJ⟩, hrN⟩ := by
                show J0.Adj ⟨e.2.2, hbJ⟩ ⟨r.1, hrJ⟩; rw [hfeq]; exact hadj_bz
              exact hrU ((cc_adj hadj').symm.trans (hcc_ab.symm.trans hUO))
          rw [hsupp0, Finset.card_empty]; exact Nat.zero_le _
        · -- Both in `GoodVerts`: `chgOf e` has ≥ 2 elements `(e.2.2, true)` and `(e.2.1, false)`!
          have haGood : e.2.1 ∈ GoodVerts := Finset.mem_filter.mpr ⟨haJ, haJ, haSD, hUO⟩
          have hbGood : e.2.2 ∈ GoodVerts := Finset.mem_filter.mpr ⟨hbJ, hbJ, hbSD, hcc_ab.symm ▸ hUO⟩
          have h2le : 2 ≤ (chgOf e).card := by
            have hsub2 : ({(e.2.2, true), (e.2.1, false)} : Finset (Role d)) ⊆ chgOf e :=
              Finset.insert_subset_iff.mpr ⟨hmem_chg_b hbGood,
                Finset.singleton_subset_iff.mpr (hmem_chg_a haGood)⟩
            have hne2 : ((e.2.2, true) : Role d) ≠ (e.2.1, false) := by simp
            calc 2 = ({(e.2.2, true), (e.2.1, false)} : Finset (Role d)).card := (Finset.card_pair hne2).symm
              _ ≤ (chgOf e).card := Finset.card_le_card hsub2
          calc (suppOf e).card
              ≤ ({((f (finPred r₀)).1, false), ((f (finSucc (finSucc r₀))).1, true)} : Finset (Role d)).card :=
                Finset.card_le_card hsupp_sub
            _ ≤ 2 := Finset.card_le_two
            _ ≤ (chgOf e).card := h2le
  -- Sum `hper_e` over `e ∈ Arr`:
  have hSupp_cov : SuppRoles ∩ GoodRoles ⊆ Arr.biUnion suppOf := by
    intro r hr
    obtain ⟨hrS, hrG⟩ := Finset.mem_inter.mp hr
    obtain ⟨_, _, e, heC, het, hfl⟩ := Finset.mem_filter.mp hrS
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heC, het⟩,
      Finset.mem_filter.mpr ⟨hr, hfl⟩⟩
  have hChg_disj : ∀ e₁ ∈ Arr, ∀ e₂ ∈ Arr, e₁ ≠ e₂ → Disjoint (chgOf e₁) (chgOf e₂) := by
    intro e₁ h1 e₂ h2 hne
    obtain ⟨h1C, h1t⟩ := Finset.mem_filter.mp h1
    obtain ⟨h2C, h2t⟩ := Finset.mem_filter.mp h2
    obtain ⟨h1S, h12v⟩ := Finset.mem_filter.mp h1C
    obtain ⟨h2S, h22v⟩ := Finset.mem_filter.mp h2C
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    have h1m := (Finset.mem_filter.mp hr1).2
    have h2m := (Finset.mem_filter.mp hr2).2
    rcases h1m with ⟨hT, hb1⟩ | ⟨hF, ha1⟩ <;> rcases h2m with ⟨hT2, hb2⟩ | ⟨hF2, ha2⟩
    · have hbeq : e₁.2.2 = e₂.2.2 := hb1.symm.trans hb2
      have haeq : e₁.2.1 = e₂.2.1 :=
        hdg.2.2.2.2.1 t ht e₁.2.2 _ _ (h1t ▸ h12v).1 (hbeq ▸ (h2t ▸ h22v).1)
      exact hne (ρ.charge_inj e₁ h1S e₂ h2S h12v h22v (h1t.trans h2t.symm) hbeq haeq)
    · exact absurd (hT.symm.trans hF2) (by decide)
    · exact absurd (hF.symm.trans hT2) (by decide)
    · have haeq : e₁.2.1 = e₂.2.1 := ha1.symm.trans ha2
      have hbeq : e₁.2.2 = e₂.2.2 :=
        hdg.2.2.2.1 t ht e₁.2.1 _ _ (h1t ▸ h12v).1 (haeq ▸ (h2t ▸ h22v).1)
      exact hne (ρ.charge_inj e₁ h1S e₂ h2S h12v h22v (h1t.trans h2t.symm) hbeq haeq)
  have hChg_sub : Arr.biUnion chgOf ⊆ ChgGood := by
    intro r hr
    obtain ⟨e, _, hr'⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_filter.mp hr').1
  have hSupp_le_Chg : (SuppRoles ∩ GoodRoles).card ≤ ChgGood.card := by
    calc (SuppRoles ∩ GoodRoles).card
        ≤ (Arr.biUnion suppOf).card := Finset.card_le_card hSupp_cov
      _ ≤ ∑ e ∈ Arr, (suppOf e).card := Finset.card_biUnion_le
      _ ≤ ∑ e ∈ Arr, (chgOf e).card := Finset.sum_le_sum hper_e
      _ = (Arr.biUnion chgOf).card := (Finset.card_biUnion hChg_disj).symm
      _ ≤ ChgGood.card := Finset.card_le_card hChg_sub
  have hUnch_le : UnchGood.card ≤ (GoodRoles \ ChgGood).card := Finset.card_le_card hUnch_sub
  have hChg_sub_G : ChgGood ⊆ GoodRoles := Finset.filter_subset _ _
  have hsp := Finset.card_sdiff_add_card_eq_card hChg_sub_G
  dsimp only
  change UnchGood.card + (SuppRoles ∩ GoodRoles).card ≤ GoodRoles.card
  omega

/-- Helper: every odd cycle `O ∈ OddCyc` contributes `≥ 5` arrows to `S_t` if it avoids `B`,
and `≥ 3` arrows in general (whenever `inactiveSet K {q} J t` is nonempty). -/
private lemma oddCyc_selected_card
    {K : Set (Fin d → ℝ)} {J F : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    {useLJ : Bool} {B X : Finset J}
    (hs : IsSparseBarrier K q J useLJ B X)
    {t : Fin d → ℝ} (ht : t ∈ F) (hDne : (inactiveSet K {q} J t).Nonempty)
    (harr_adj : ∀ x y, shiftArrow K {q} J F t x y →
      AreCompatible K x y ∧ ∀ q' ∈ ({q} : Finset (Fin d → ℝ)), x + y - q' ∉ K)
    {O : Finset (Fin d → ℝ)} (hOJ : O ⊆ J) (hOodd : Odd O.card) (hOge3 : 3 ≤ O.card)
    {f : Fin O.card → Fin d → ℝ} (hfinj : Function.Injective f)
    (hfO : ∀ r, f r ∈ O) (hfarr : ∀ r, shiftArrow K {q} J F t (f r) (f (finSucc r))) :
    let StO := ((selectedArrows K q J F B X).filter (fun e => e.1 = t)).filter
      (fun e => e.2.1 ∈ O ∧ e.2.2 ∈ O)
    3 ≤ StO.card ∧ ((∀ r, (⟨f r, hOJ (hfO r)⟩ : J) ∉ B) → 5 ≤ StO.card) := by
  classical
  let fJ : Fin O.card → J := fun r => ⟨f r, hOJ (hfO r)⟩
  have hfJ_cyc : IsOddCycleMap (unblockedGraph K {q} J) O.card fJ :=
    ⟨hOodd, hOge3, fun r₁ r₂ h => hfinj (congrArg Subtype.val h),
     fun r => harr_adj (f r) (f (finSucc r)) (hfarr r)⟩
  let Kept := Finset.univ.filter (fun r : Fin O.card => sparseKeptCycleEdge B X fJ r)
  let StO := ((selectedArrows K q J F B X).filter (fun e => e.1 = t)).filter
    (fun e => e.2.1 ∈ O ∧ e.2.2 ∈ O)
  have hKept_le : Kept.card ≤ StO.card := by
    refine Finset.card_le_card_of_injOn (fun r => (t, f r, f (finSucc r))) ?_ ?_
    · intro r hr
      have hk := (Finset.mem_filter.mp hr).2
      have hpred : f (finPred r) ≠ f (finSucc r) := fun heq =>
        finPred_ne_finSucc_of_ge3 hOge3 r (hfinj heq)
      have hsucc2 : f (finSucc (finSucc r)) ≠ f r := fun heq =>
        finSucc_finSucc_ne_of_ge3 hOge3 r (hfinj heq)
      have hpred_arr : shiftArrow K {q} J F t (f (finPred r)) (f r) := by
        have h := hfarr (finPred r)
        rwa [finSucc_finPred_eq hOge3 r] at h
      have hsel : isSelectableArrow K {q} J F t (f r) (f (finSucc r)) :=
        ⟨ht, hfarr r, ⟨f (finPred r), hpred, hpred_arr⟩,
         ⟨f (finSucc (finSucc r)), hsucc2, hfarr (finSucc r)⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ht, Finset.mem_product.mpr ⟨hOJ (hfO r), hOJ (hfO (finSucc r))⟩⟩,
         hsel, hDne, O.card, fJ, r, hfJ_cyc, hfarr, rfl, rfl, hk⟩, rfl⟩,
        hfO r, hfO (finSucc r)⟩
    · intro r₁ _ r₂ _ heq
      exact hfinj (congrArg (fun p => p.2.1) heq)
  dsimp only
  change 3 ≤ StO.card ∧ ((∀ r, fJ r ∉ B) → 5 ≤ StO.card)
  constructor
  · by_cases hB : ∃ r, fJ r ∈ B
    · have h3 := hs.2.2.2 O.card fJ hfJ_cyc hB
      have h3' : 3 ≤ Kept.card := by convert h3 using 1
      omega
    · push_neg at hB
      have h5 := hs.2.2.1 O.card fJ hfJ_cyc hB
      have h5' : 5 ≤ (Finset.univ.filter (fun r : Fin O.card => fJ r ∉ X ∧ fJ (finSucc r) ∉ X)).card := by
        convert h5 using 1; congr 1; ext r; simp
      have hsub : Finset.univ.filter (fun r : Fin O.card => fJ r ∉ X ∧ fJ (finSucc r) ∉ X) ⊆ Kept := by
        intro r hr
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2,
          fun h => hB r h.1, fun h => hB (finSucc r) h.1⟩
      have hle := Finset.card_le_card hsub
      omega
  · intro hnoB
    have h5 := hs.2.2.1 O.card fJ hfJ_cyc hnoB
    have h5' : 5 ≤ (Finset.univ.filter (fun r : Fin O.card => fJ r ∉ X ∧ fJ (finSucc r) ∉ X)).card := by
      convert h5 using 1; congr 1; ext r; simp
    have hsub : Finset.univ.filter (fun r : Fin O.card => fJ r ∉ X ∧ fJ (finSucc r) ∉ X) ⊆ Kept := by
      intro r hr
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2,
        fun h => hnoB r h.1, fun h => hnoB (finSucc r) h.1⟩
    have hle := Finset.card_le_card hsub
    omega

set_option maxHeartbeats 1200000 in
private theorem sparse_role_estimates (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {J F : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hJ : (J : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqJ : q ∉ J)
    (hTF : IsTriangleFree (compatGraph K J))
    (hEven : Even J.card) (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    {useLJ : Bool} {B X : Finset J}
    (hs : IsSparseBarrier K q J useLJ B X)
    (ρ : RolesAssignment K {q} J F (selectedArrows K q J F B X))
    (t : Fin d → ℝ) (ht : t ∈ F)
    (hdef : uncharged ρ t < (inactiveSet K {q} J t).card) :
    let L := ((selectedArrows K q J F B X).filter (fun e => e.1 = t)).card
    let D := inactiveSet K {q} J t
    L ≤ sent ρ t + 2 * (D.card + uncharged ρ t) ∧
    (D.card = 1 → uncharged ρ t = 0 → 3 ≤ L) ∧
    (D.card = 2 → uncharged ρ t < 2 →
      10 ≤ L ∨ (uncharged ρ t = 1 ∧ 1 ≤ sent ρ t)) := by
  classical
  have hQ : (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K := by simpa using hq
  have hdis : Disjoint ({q} : Finset (Fin d → ℝ)) J := by simp [hqJ]
  have hdg := lemma_midpoint_digraph hd hK hQ hJ hdis hTF hF
  let W := activeSet K {q} J t
  let D := inactiveSet K {q} J t
  let St := (selectedArrows K q J F B X).filter (fun e => e.1 = t)
  have hfd : FuncDigraph W (shiftArrow K {q} J F t) :=
    ⟨fun _ _ h => h.2.1, fun _ _ h => h.1, fun _ h => h.2.2.1 rfl,
     hdg.2.2.2.1 t ht, hdg.2.2.2.2.1 t ht⟩
  have hWJ : W ⊆ J := fun x hx => (activeSet_mem_iff.mp hx).1
  -- (1) General role bound `L ≤ sent + 2 * (D.card + uncharged)`
  have hroles : St.card ≤ sent ρ t + 2 * (D.card + uncharged ρ t) := by
    have hb := sparse_role_budget hd hK hJ hq hqJ hTF hF
      (fun e he => selected_selectable e he) ρ ht ∅ ∅
      (Finset.empty_subset _) (Finset.empty_subset _)
      (fun _ _ _ _ => Finset.notMem_empty _) (fun _ _ _ _ => Finset.notMem_empty _)
      (Finset.disjoint_empty_left _) (fun _ _ _ => ⟨fun _ _ _ => Finset.notMem_empty _,
        fun _ _ _ => Finset.notMem_empty _⟩) 0 (by simp)
    simpa using hb
  -- Helper: every charged path has length 2, so `OddStarts.card ≤ uncharged ρ t`
  let Starts := fdStarts W (shiftArrow K {q} J F t)
  let OddStarts := Starts.filter (fun s => Odd (fdPathLen hfd s))
  let ChgStarts := Starts.filter (fun s =>
    ∃ e ∈ chargingArrows ρ, ρ.termS e = t ∧ e.2.2 = s)
  have hChg_card : ChgStarts.card = received ρ t := by
    let Arr := (chargingArrows ρ).filter (fun e => ρ.termS e = t)
    symm
    refine Finset.card_bij (fun e _ => e.2.2) ?_ ?_ ?_
    · intro e he
      obtain ⟨heC, het⟩ := Finset.mem_filter.mp he
      obtain ⟨_, h2v⟩ := Finset.mem_filter.mp heC
      have h2vt : isTwoVertexPath K {q} J F t e.2.2 e.2.1 := het ▸ h2v
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h2vt.1.2.1, h2vt.2.1⟩, e, heC, het, rfl⟩
    · intro e₁ h1 e₂ h2 hbeq
      obtain ⟨h1C, h1t⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2C, h2t⟩ := Finset.mem_filter.mp h2
      obtain ⟨h1S, h12v⟩ := Finset.mem_filter.mp h1C
      obtain ⟨h2S, h22v⟩ := Finset.mem_filter.mp h2C
      have haeq : e₁.2.1 = e₂.2.1 :=
        hdg.2.2.2.2.1 t ht e₁.2.2 _ _ (h1t ▸ h12v).1 (hbeq ▸ (h2t ▸ h22v).1)
      exact ρ.charge_inj e₁ h1S e₂ h2S h12v h22v (h1t.trans h2t.symm) hbeq haeq
    · intro s hs
      obtain ⟨_, e, heC, het, rfl⟩ := Finset.mem_filter.mp hs
      exact ⟨e, Finset.mem_filter.mpr ⟨heC, het⟩, rfl⟩
  have hChg_len2 : ∀ s ∈ ChgStarts, fdPathLen hfd s = 2 := by
    intro s hs
    obtain ⟨hsS, e, heC, het, rfl⟩ := Finset.mem_filter.mp hs
    obtain ⟨_, h2v⟩ := Finset.mem_filter.mp heC
    have h2vt : isTwoVertexPath K {q} J F t e.2.2 e.2.1 := het ▸ h2v
    have ⟨hsW, hst⟩ := Finset.mem_filter.mp hsS
    have h0 : fdWalk (shiftArrow K {q} J F t) e.2.2 0 = some e.2.2 := rfl
    have h1 : fdWalk (shiftArrow K {q} J F t) e.2.2 1 = some e.2.1 := by
      simp [fdWalk, (fdNext_eq_some hfd).mpr h2vt.1]
    have h2 : fdWalk (shiftArrow K {q} J F t) e.2.2 2 = none := by
      change (fdWalk (shiftArrow K {q} J F t) e.2.2 1).bind (fdNext (shiftArrow K {q} J F t)) = none
      rw [h1, Option.bind_some]
      unfold fdNext
      rw [dif_neg (by push_neg; exact h2vt.2.2)]
    unfold fdPathLen
    rw [dif_pos ⟨hsW, hst⟩]
    apply le_antisymm
    · exact Nat.find_min' (fdWalk_terminates hfd hsW hst) h2
    · by_contra hlt
      push_neg at hlt
      have h0' := fdWalk_none_mono (show Nat.find (fdWalk_terminates hfd hsW hst) ≤ 1 by omega)
        (Nat.find_spec (fdWalk_terminates hfd hsW hst))
      rw [h0'] at h1
      exact absurd h1 (by simp)
  have hOdd_disj_Chg : Disjoint OddStarts ChgStarts := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    have hodd := (Finset.mem_filter.mp h1).2
    rw [hChg_len2 s h2] at hodd
    exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ hodd
  have hStarts_card : Starts.card = numDirectedPaths K {q} J F t := by
    unfold numDirectedPaths
    congr 1; ext x; constructor
    · intro h; have hm := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hm.1, hm.1, hm.2⟩
    · intro h; have hm := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hm.1, hm.2.2⟩
  have hOddStarts_le : OddStarts.card ≤ uncharged ρ t := by
    have hsub : OddStarts ∪ ChgStarts ⊆ Starts :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle := (Finset.card_union_of_disjoint hOdd_disj_Chg).symm ▸ Finset.card_le_card hsub
    rw [hStarts_card, hChg_card] at hle
    unfold uncharged; omega
  -- (2) Case `D.card = 1 ∧ uncharged ρ t = 0 → 3 ≤ St.card`
  have hone : D.card = 1 → uncharged ρ t = 0 → 3 ≤ St.card := by
    intro hD1 hg0
    have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
    have hWodd : Odd W.card := by
      have hsum : W.card + D.card = J.card := active_inactive_card K q J t
      rcases hEven with ⟨m, hm⟩
      exact ⟨m - 1, by omega⟩
    let pick0 : Finset (Fin d → ℝ) → Fin d → ℝ := fun O =>
      if h : O.Nonempty then Classical.choose h else 0
    obtain ⟨OddCyc, mate, hOC, _, _, _, hinv, hfixOut, _, _, hfixW⟩ :=
      fd_involution_matching hfd (fun _ => false) pick0 (fun O hO => by
        simp only [pick0, dif_pos hO]; exact Classical.choose_spec hO)
    -- If `OddCyc = ∅`, then `mate` is a fixed-point-free involution on `W` (since `OddStarts = ∅`),
    -- contradicting `Odd W.card`!
    have hOC_ne : OddCyc.Nonempty := by
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      have hOdd0 : OddStarts.card = 0 := by omega
      have hnoFix : ∀ x ∈ W, mate x ≠ x := by
        intro x hxW hfx
        rcases (hfixW x hxW).mp hfx with ⟨s, hs, hodd, _⟩ | ⟨O, hO, _⟩
        · have : s ∈ OddStarts := Finset.mem_filter.mpr ⟨hs, hodd⟩
          have : 0 < OddStarts.card := Finset.card_pos.mpr ⟨s, this⟩
          omega
        · rw [hEmp] at hO; exact Finset.notMem_empty _ hO
      have hmemW : ∀ x ∈ W, mate x ∈ W := by
        intro x hxW
        by_contra hnm
        have := hfixOut (mate x) hnm
        rw [hinv x] at this
        exact hnoFix x hxW this.symm
      let P : Finset (Sym2 (Fin d → ℝ)) := W.image (fun x => s(x, mate x))
      have h2P : 2 * P.card = W.card := by
        have hfib := Finset.card_eq_sum_card_fiberwise (f := fun x => s(x, mate x)) (s := W) (t := P)
          (fun x hx => Finset.mem_image_of_mem _ hx)
        rw [hfib]
        have h2 : ∀ e ∈ P, (W.filter (fun x => s(x, mate x) = e)).card = 2 := by
          intro e he
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
          have hset : W.filter (fun x => s(x, mate x) = s(u, mate u)) = {u, mate u} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨_, heq⟩; exact Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left x (mate x))
            · rintro (rfl | rfl)
              · exact ⟨hu, rfl⟩
              · exact ⟨hmemW u hu, by rw [hinv u, Sym2.eq_swap]⟩
          rw [hset, Finset.card_pair (hnoFix u hu).symm]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
      exact (Nat.not_even_iff_odd.mpr hWodd) ⟨P.card, by omega⟩
    obtain ⟨O, hO⟩ := hOC_ne
    obtain ⟨hOW, hOodd, hOge3, f, hfinj, hfO, hfarr⟩ := hOC O hO
    have h3 := (oddCyc_selected_card hs ht hDne (hdg.2.2.2.2.2 t ht)
      (hOW.trans hWJ) hOodd hOge3 hfinj hfO hfarr).1
    exact h3.trans (Finset.card_le_card (Finset.filter_subset _ _))
  -- (3) Case `D.card = 2 ∧ uncharged ρ t < 2`
  have htwo : D.card = 2 → uncharged ρ t < 2 →
      10 ≤ St.card ∨ (uncharged ρ t = 1 ∧ 1 ≤ sent ρ t) := by
    intro hD2 hg2
    have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, v, huv, hDuv⟩ := Finset.card_eq_two.mp hD2
    have huD : u ∈ D := hDuv ▸ Finset.mem_insert_self u {v}
    have hvD : v ∈ D := hDuv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    have huJ : u ∈ J := (inactive_light huD).1
    have hvJ : v ∈ J := (inactive_light hvD).1
    have hsup : IsSupportedPair K q u v := inactive_supported_pair hq (hF ht) huD hvD huv
    obtain ⟨XD, hXDX, hSD_bound⟩ := hs.2.1 ⟨u, huJ⟩ ⟨v, hvJ⟩ hsup
    let uJ : J := ⟨u, huJ⟩
    let vJ : J := ⟨v, hvJ⟩
    let SD : Finset J := B ∪ {uJ, vJ} ∪ XD
    let DJ : Finset J := {uJ, vJ}
    have hDJ_card : DJ.card = 2 := Finset.card_pair (fun h => huv (congrArg Subtype.val h))
    have hDJ_sub : DJ ⊆ SD := fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)
    have hDSD_mem : ∀ x : J, x.1 ∈ D ↔ x ∈ DJ := fun x => by
      simp only [DJ, hDuv, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.imp Subtype.ext Subtype.ext, fun h => h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
    let J0 := if useLJ then supportedUnblockedGraph K q J else unblockedGraph K {q} J
    have hSD_le_odd : SD.card ≤ oddComponentsCount (J0.induce {w : J | w ∉ SD}) := by
      dsimp only at hSD_bound
      convert hSD_bound using 1
      · congr 1; ext x; simp [SD, uJ, vJ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      · exact oddComponentsCount_induce_congr (by ext x; simp [SD, uJ, vJ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton])
    -- Choose `pickCyc O`: if `O` meets `SD`, pick a vertex in `O ∩ SD`, else arbitrary `x ∈ O`
    let pickSD : Finset (Fin d → ℝ) → Fin d → ℝ := fun O =>
      if h1 : ∃ x ∈ O, ∃ hx : x ∈ J, (⟨x, hx⟩ : J) ∈ SD then Classical.choose h1
      else if h2 : O.Nonempty then Classical.choose h2 else 0
    have hpickSD : ∀ O : Finset (Fin d → ℝ), O.Nonempty → pickSD O ∈ O := fun O hO => by
      unfold pickSD
      by_cases h1 : ∃ x ∈ O, ∃ hx : x ∈ J, (⟨x, hx⟩ : J) ∈ SD
      · rw [dif_pos h1]; exact (Classical.choose_spec h1).1
      · rw [dif_neg h1, dif_pos hO]; exact Classical.choose_spec hO
    -- Lift any `mate` from `fd_involution_matching` to `J → J` and apply `involution_matching_barrier`
    have hmatch_for : ∀ (fl : (Fin d → ℝ) → Bool),
        ∃ (OddCyc : Finset (Finset (Fin d → ℝ))) (mateJ : J → J),
          (∀ O ∈ OddCyc, O ⊆ W ∧ Odd O.card ∧ 3 ≤ O.card ∧
            ∃ (f : Fin O.card → Fin d → ℝ), Function.Injective f ∧
              (∀ r, f r ∈ O) ∧ (∀ r, shiftArrow K {q} J F t (f r) (f (finSucc r)))) ∧
          (∀ O₁ ∈ OddCyc, ∀ O₂ ∈ OddCyc, O₁ ≠ O₂ → Disjoint O₁ O₂) ∧
          (∀ (k : ℕ) (f : Fin k → Fin d → ℝ), Odd k → 3 ≤ k → Function.Injective f →
            (∀ r, shiftArrow K {q} J F t (f r) (f (finSucc r))) →
            ∃ O ∈ OddCyc, ∀ r, f r ∈ O) ∧
          Function.Involutive mateJ ∧
          (∀ x ∈ DJ, mateJ x = x) ∧
          (∀ x, mateJ x ≠ x → J0.Adj x (mateJ x)) ∧
          (∀ s ∈ Starts, fdPathLen hfd s = 2 →
            ∀ (hsJ : s ∈ J) (heJ : fdPathEnd hfd s ∈ J),
              mateJ ⟨s, hsJ⟩ = ⟨fdPathEnd hfd s, heJ⟩ ∧ mateJ ⟨fdPathEnd hfd s, heJ⟩ = ⟨s, hsJ⟩) ∧
          (∀ x : J, x ∉ DJ → (mateJ x = x ↔
            (∃ s ∈ OddStarts, x.1 = if fl s then fdPathEnd hfd s else s) ∨
            (∃ O ∈ OddCyc, x.1 = pickSD O))) := by
      intro fl
      obtain ⟨OddCyc, mate, hOC, hOCdisj, _, hOCall, hinv, hfixOut, hadjM, h2match, hfixW⟩ :=
        fd_involution_matching hfd fl pickSD hpickSD
      have hmateJ_mem : ∀ x : J, mate x.1 ∈ J := fun x => by
        by_cases hxW : x.1 ∈ W
        · by_cases hfx : mate x.1 = x.1
          · rw [hfx]; exact x.2
          · rcases hadjM x.1 hfx with h1 | h2
            · exact hWJ (hfd.mem_right _ _ h1)
            · exact hWJ (hfd.mem_left _ _ h2)
        · rw [hfixOut x.1 hxW]; exact x.2
      let mateJ : J → J := fun x => ⟨mate x.1, hmateJ_mem x⟩
      refine ⟨OddCyc, mateJ, hOC, hOCdisj, hOCall, ?_, ?_, ?_, ?_, ?_⟩
      · intro x; apply Subtype.ext; exact hinv x.1
      · intro x hxD
        have hxNW : x.1 ∉ W := fun h => (activeSet_mem_iff.mp h).2 ((hDSD_mem x).mpr hxD)
        exact Subtype.ext (hfixOut x.1 hxNW)
      · intro x hne
        have hne1 : mate x.1 ≠ x.1 := fun h => hne (Subtype.ext h)
        have hH : (unblockedGraph K {q} J).Adj x (mateJ x) := by
          rcases hadjM x.1 hne1 with h1 | h2
          · exact hdg.2.2.2.2.2 t ht x.1 (mate x.1) h1
          · exact SimpleGraph.Adj.symm (G := unblockedGraph K {q} J) (hdg.2.2.2.2.2 t ht (mate x.1) x.1 h2)
        cases useLJ
        · exact hH
        · exact Or.inl ⟨hH.1, hH.2 q (Finset.mem_singleton_self q)⟩
      · intro s hs hlen hsJ heJ
        have ⟨h1, h2⟩ := h2match s hs hlen
        exact ⟨Subtype.ext h1, Subtype.ext h2⟩
      · intro x hxND
        have hxW : x.1 ∈ W := activeSet_mem_iff.mpr ⟨x.2, fun h => hxND ((hDSD_mem x).mp h)⟩
        constructor
        · intro hfx
          rcases (hfixW x.1 hxW).mp (congrArg Subtype.val hfx) with ⟨s, hs, hodd, heq⟩ | ⟨O, hO, heq⟩
          · exact Or.inl ⟨s, Finset.mem_filter.mpr ⟨hs, hodd⟩, heq⟩
          · exact Or.inr ⟨O, hO, heq⟩
        · rintro (⟨s, hs, heq⟩ | ⟨O, hO, heq⟩)
          · exact Subtype.ext ((hfixW x.1 hxW).mpr (Or.inl ⟨s, (Finset.mem_filter.mp hs).1,
              (Finset.mem_filter.mp hs).2, heq⟩))
          · exact Subtype.ext ((hfixW x.1 hxW).mpr (Or.inr ⟨O, hO, heq⟩))
    -- Instantiate with `fl = fun _ => false` (left-exposing)
    obtain ⟨OddCyc, mateL, hOC, hOCdisj, hOCall, hinvL, hDfixL, hadjL, h2mL, hfixL⟩ :=
      hmatch_for (fun _ => false)
    let M0Set := OddCyc.filter (fun O => ∀ x ∈ O, ∀ hx : x ∈ J, (⟨x, hx⟩ : J) ∉ SD)
    let M1Set := OddCyc.filter (fun O => ∃ x ∈ O, ∃ hx : x ∈ J, (⟨x, hx⟩ : J) ∈ SD)
    -- Apply `involution_matching_barrier` to `mateL`
    have hbarL := involution_matching_barrier J0 SD DJ hDJ_sub mateL hinvL hDfixL hadjL
    let ExpOutL := Finset.univ.filter (fun x : J => x ∉ SD ∧ mateL x = x)
    let ExpSDL := SD.filter (fun x : J => x ∉ DJ ∧ mateL x = x)
    -- Bound `ExpOutL.card ≤ OddStarts.card + M0Set.card` and `M1Set.card ≤ ExpSDL.card`
    have hExpOut_le : ExpOutL.card ≤ OddStarts.card + M0Set.card := by
      let E1 := ExpOutL.filter (fun x : J => ∃ s ∈ OddStarts, x.1 = s)
      let E2 := ExpOutL.filter (fun x : J => ∃ O ∈ M0Set, x.1 = pickSD O)
      have hcov : ExpOutL ⊆ E1 ∪ E2 := by
        intro x hx
        obtain ⟨_, hxNSD, hfx⟩ := Finset.mem_filter.mp hx
        have hxND : x ∉ DJ := fun h => hxNSD (hDJ_sub h)
        rcases (hfixL x hxND).mp hfx with ⟨s, hs, heq⟩ | ⟨O, hO, heq⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, s, hs, by simpa using heq⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, O, ?_, heq⟩)
          refine Finset.mem_filter.mpr ⟨hO, ?_⟩
          by_contra hmeet; push_neg at hmeet
          have hpick_in : (⟨pickSD O, (hOC O hO).1 (hpickSD O (Finset.card_pos.mp (by have := (hOC O hO).2.2.1; omega))) |> hWJ⟩ : J) ∈ SD := by
            have h1 : ∃ y ∈ O, ∃ hy : y ∈ J, (⟨y, hy⟩ : J) ∈ SD := hmeet
            simp only [pickSD, dif_pos h1]
            exact (Classical.choose_spec h1).2.choose_spec
          have : x ∈ SD := by convert hpick_in using 1; exact Subtype.ext heq
          exact hxNSD this
      have hE1 : E1.card ≤ OddStarts.card :=
        Finset.card_le_card_of_injOn Subtype.val
          (fun x hx => by obtain ⟨_, s, hs, hxs⟩ := Finset.mem_filter.mp hx; exact hxs ▸ hs)
          (fun _ _ _ _ h => Subtype.ext h)
      have hE2 : E2.card ≤ M0Set.card := by
        refine Finset.card_le_card_of_injOn
          (fun x => if h : ∃ O ∈ M0Set, x.1 = pickSD O then Classical.choose h else ∅) ?_ ?_
        · intro x hx
          have h := (Finset.mem_filter.mp hx).2
          simp only [dif_pos h]; exact (Classical.choose_spec h).1
        · intro x₁ h1 x₂ h2 heq
          have he1 := (Finset.mem_filter.mp h1).2
          have he2 := (Finset.mem_filter.mp h2).2
          simp only [dif_pos he1, dif_pos he2] at heq
          exact Subtype.ext ((Classical.choose_spec he1).2.trans
            ((congrArg pickSD heq).trans (Classical.choose_spec he2).2.symm))
      calc ExpOutL.card ≤ (E1 ∪ E2).card := Finset.card_le_card hcov
        _ ≤ E1.card + E2.card := Finset.card_union_le _ _
        _ ≤ OddStarts.card + M0Set.card := Nat.add_le_add hE1 hE2
    have hM1_le : M1Set.card ≤ ExpSDL.card := by
      let mapM1 : Finset (Fin d → ℝ) → J := fun O =>
        if h : O ∈ M1Set then
          ⟨pickSD O, hWJ ((hOC O (Finset.mem_filter.mp h).1).1
            (hpickSD O (Finset.card_pos.mp (by have := (hOC O (Finset.mem_filter.mp h).1).2.2.1; omega))))⟩
        else uJ
      refine Finset.card_le_card_of_injOn mapM1 ?_ ?_
      · intro O hO
        have hOA := (Finset.mem_filter.mp hO).1
        have hmeet := (Finset.mem_filter.mp hO).2
        have hpkO : pickSD O ∈ O := hpickSD O (Finset.card_pos.mp (by have := (hOC O hOA).2.2.1; omega))
        have hpkW : pickSD O ∈ W := (hOC O hOA).1 hpkO
        have hpkSD : (⟨pickSD O, hWJ hpkW⟩ : J) ∈ SD := by
          simp only [pickSD, dif_pos hmeet]
          exact (Classical.choose_spec hmeet).2.choose_spec
        have hpkND : (⟨pickSD O, hWJ hpkW⟩ : J) ∉ DJ := fun h =>
          (activeSet_mem_iff.mp hpkW).2 ((hDSD_mem _).mpr h)
        have hO' : O ∈ M1Set := hO
        have hval : mapM1 O = ⟨pickSD O, hWJ hpkW⟩ := by dsimp only [mapM1]; rw [dif_pos hO']
        rw [hval]
        exact Finset.mem_filter.mpr ⟨hpkSD, hpkND, (hfixL _ hpkND).mpr (Or.inr ⟨O, hOA, rfl⟩)⟩
      · intro O₁ h1 O₂ h2 heq
        have h1' : O₁ ∈ M1Set := h1
        have h2' : O₂ ∈ M1Set := h2
        have h1A := (Finset.mem_filter.mp h1').1
        have h2A := (Finset.mem_filter.mp h2').1
        have hp1 : pickSD O₁ ∈ O₁ := hpickSD O₁ (Finset.card_pos.mp (by have := (hOC O₁ h1A).2.2.1; omega))
        have hp2 : pickSD O₂ ∈ O₂ := hpickSD O₂ (Finset.card_pos.mp (by have := (hOC O₂ h2A).2.2.1; omega))
        have hval1 : (mapM1 O₁).1 = pickSD O₁ := by dsimp only [mapM1]; rw [dif_pos h1']
        have hval2 : (mapM1 O₂).1 = pickSD O₂ := by dsimp only [mapM1]; rw [dif_pos h2']
        have hpeq : pickSD O₁ = pickSD O₂ := hval1.symm.trans ((congrArg Subtype.val heq).trans hval2)
        by_contra hne
        exact Finset.disjoint_left.mp (hOCdisj O₁ h1A O₂ h2A hne) hp1 (hpeq ▸ hp2)
    -- Now check `M0Set.card ≥ 2` vs `M0Set.card ≤ 1`!
    have hbar_ineq : SD.card + ExpSDL.card ≤ ExpOutL.card + (SD.card - 2) := by
      have h1 := hbarL.1
      rw [hDJ_card] at h1
      exact (Nat.add_le_add_right hSD_le_odd _).trans h1
    have hSD_ge2 : 2 ≤ SD.card := hDJ_card ▸ Finset.card_le_card hDJ_sub
    by_cases hM0_ge2 : 2 ≤ M0Set.card
    · -- Two disjoint odd cycles avoiding `SD ⊇ B`: `5 + 5 = 10 ≤ St.card`!
      left
      obtain ⟨O₁, hO1, O₂, hO2, hO12⟩ := Finset.one_lt_card.mp (by omega : 1 < M0Set.card)
      have hO1A := (Finset.mem_filter.mp hO1).1
      have hO2A := (Finset.mem_filter.mp hO2).1
      obtain ⟨h1W, h1odd, h1ge3, f₁, h1inj, h1O, h1arr⟩ := hOC O₁ hO1A
      obtain ⟨h2W, h2odd, h2ge3, f₂, h2inj, h2O, h2arr⟩ := hOC O₂ hO2A
      have h5_1 := (oddCyc_selected_card hs ht hDne (hdg.2.2.2.2.2 t ht)
        (h1W.trans hWJ) h1odd h1ge3 h1inj h1O h1arr).2
        (fun r hB => (Finset.mem_filter.mp hO1).2 (f₁ r) (h1O r) _ (Finset.mem_union_left _ (Finset.mem_union_left _ hB)))
      have h5_2 := (oddCyc_selected_card hs ht hDne (hdg.2.2.2.2.2 t ht)
        (h2W.trans hWJ) h2odd h2ge3 h2inj h2O h2arr).2
        (fun r hB => (Finset.mem_filter.mp hO2).2 (f₂ r) (h2O r) _ (Finset.mem_union_left _ (Finset.mem_union_left _ hB)))
      have hdisj_St : Disjoint (St.filter (fun e => e.2.1 ∈ O₁ ∧ e.2.2 ∈ O₁))
          (St.filter (fun e => e.2.1 ∈ O₂ ∧ e.2.2 ∈ O₂)) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        exact Finset.disjoint_left.mp (hOCdisj O₁ hO1A O₂ hO2A hO12)
          (Finset.mem_filter.mp he1).2.1 (Finset.mem_filter.mp he2).2.1
      have hsub_St : St.filter (fun e => e.2.1 ∈ O₁ ∧ e.2.2 ∈ O₁) ∪
          St.filter (fun e => e.2.1 ∈ O₂ ∧ e.2.2 ∈ O₂) ⊆ St :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcard_u := Finset.card_le_card hsub_St
      rw [Finset.card_union_of_disjoint hdisj_St] at hcard_u
      change 10 ≤ St.card
      have h5_1' : 5 ≤ (St.filter (fun e => e.2.1 ∈ O₁ ∧ e.2.2 ∈ O₁)).card := h5_1
      have h5_2' : 5 ≤ (St.filter (fun e => e.2.1 ∈ O₂ ∧ e.2.2 ∈ O₂)).card := h5_2
      omega
    · -- Tight case! `uncharged = 1`, `OddStarts.card = 1`, `M0Set.card = 1`, `M1Set.card = 0`, `ExpSDL.card = 0`, `ExpOutL.card = 2`!
      right
      have hg1 : uncharged ρ t = 1 := by omega
      have hOdd1 : OddStarts.card = 1 := by omega
      have hM0_1 : M0Set.card = 1 := by omega
      have hM1_0 : M1Set.card = 0 := by omega
      have hExpOut2 : ExpOutL.card = 2 := by omega
      have htightL_eq : oddComponentsCount (J0.induce {w : J | w ∉ SD}) =
          ExpOutL.card + (SD.card - DJ.card) := by
        have hbar1 : oddComponentsCount (J0.induce {w : J | w ∉ SD}) + ExpSDL.card ≤
            ExpOutL.card + (SD.card - DJ.card) := hbarL.1
        rw [hDJ_card] at hbar1 ⊢
        omega
      obtain ⟨_, hMatL_SD, hExpL_prop, _⟩ := hbarL.2 htightL_eq
      obtain ⟨P_s, hPs_eq⟩ := Finset.card_eq_one.mp hOdd1
      obtain ⟨O, hO_eq⟩ := Finset.card_eq_one.mp hM0_1
      have hPs_mem : P_s ∈ OddStarts := hPs_eq ▸ Finset.mem_singleton_self P_s
      have hPs_S : P_s ∈ Starts := (Finset.mem_filter.mp hPs_mem).1
      have hPs_odd : Odd (fdPathLen hfd P_s) := (Finset.mem_filter.mp hPs_mem).2
      have hPs_W : P_s ∈ W := (Finset.mem_filter.mp hPs_S).1
      have hPs_J : P_s ∈ J := hWJ hPs_W
      have hO_mem : O ∈ M0Set := hO_eq ▸ Finset.mem_singleton_self O
      have hO_A : O ∈ OddCyc := (Finset.mem_filter.mp hO_mem).1
      have hO_avoid : ∀ x ∈ O, ∀ hx : x ∈ J, (⟨x, hx⟩ : J) ∉ SD := (Finset.mem_filter.mp hO_mem).2
      obtain ⟨hOW, hOodd, hOge3, fO, hfOinj, hfOO, hfOarr⟩ := hOC O hO_A
      -- Also `OddCyc = {O}` (since `M1Set.card = 0`!)
      have hOC_eq : OddCyc = {O} := by
        have hsub : OddCyc ⊆ M0Set ∪ M1Set := by
          intro O' hO'
          by_cases hm : ∃ x ∈ O', ∃ hx : x ∈ J, (⟨x, hx⟩ : J) ∈ SD
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hO', hm⟩)
          · push_neg at hm
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hO', hm⟩)
        have hM1e : M1Set = ∅ := Finset.card_eq_zero.mp hM1_0
        rw [hO_eq, hM1e, Finset.union_empty] at hsub
        exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hO_A)
      -- `5 ≤ St.card` from `O`
      have hL5 : 5 ≤ St.card := by
        have h5 := (oddCyc_selected_card hs ht hDne (hdg.2.2.2.2.2 t ht)
          (hOW.trans hWJ) hOodd hOge3 hfOinj hfOO hfOarr).2
          (fun r hB => hO_avoid (fO r) (hfOO r) _ (Finset.mem_union_left _ (Finset.mem_union_left _ hB)))
        exact h5.trans (Finset.card_le_card (Finset.filter_subset _ _))
      -- Identify `P_s` and `vO := pickSD O` as the 2 elements of `ExpOutL`!
      set vO := pickSD O
      have hvO_O : vO ∈ O := hpickSD O (Finset.card_pos.mp (by omega))
      have hvO_W : vO ∈ W := hOW hvO_O
      have hvO_J : vO ∈ J := hWJ hvO_W
      have hvO_NSD : (⟨vO, hvO_J⟩ : J) ∉ SD := hO_avoid vO hvO_O hvO_J
      have hvO_ND : (⟨vO, hvO_J⟩ : J) ∉ DJ := fun h => hvO_NSD (hDJ_sub h)
      have hvO_Exp : (⟨vO, hvO_J⟩ : J) ∈ ExpOutL :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvO_NSD, (hfixL _ hvO_ND).mpr (Or.inr ⟨O, hO_A, rfl⟩)⟩
      have hPs_ND : (⟨P_s, hPs_J⟩ : J) ∉ DJ := fun h => (activeSet_mem_iff.mp hPs_W).2 ((hDSD_mem _).mpr h)
      have hPs_fixL : mateL ⟨P_s, hPs_J⟩ = ⟨P_s, hPs_J⟩ :=
        (hfixL _ hPs_ND).mpr (Or.inl ⟨P_s, hPs_mem, by simp⟩)
      have hPs_NSD : (⟨P_s, hPs_J⟩ : J) ∉ SD := by
        intro hSD
        have hmat := (hMatL_SD ⟨P_s, hPs_J⟩ hSD hPs_ND).1
        exact hmat hPs_fixL
      have hPs_Exp : (⟨P_s, hPs_J⟩ : J) ∈ ExpOutL :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPs_NSD, hPs_fixL⟩
      -- Let `Grem := J0.induce {w | w ∉ SD}` and `U_O := cc(vO)`
      let Grem := J0.induce {w : J | w ∉ SD}
      let U_O := Grem.connectedComponentMk ⟨⟨vO, hvO_J⟩, hvO_NSD⟩
      -- `P_s` and `vO` are in DIFFERENT components of `Grem`!
      have hPs_ne_vO : (⟨P_s, hPs_J⟩ : J) ≠ ⟨vO, hvO_J⟩ := by
        intro heq
        have hPeq : P_s = vO := congrArg Subtype.val heq
        obtain ⟨r, hr⟩ : ∃ r : Fin O.card, fO r = vO := by
          have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
            (fun x hx => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx; exact hfOO r)
            (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (himg.symm ▸ hvO_O)
          exact ⟨r, hr⟩
        have hpr := hfOarr (finPred r)
        rw [finSucc_finPred_eq hOge3 r, hr, ← hPeq] at hpr
        exact (Finset.mem_filter.mp hPs_S).2 _ hpr
      have hPs_ne_UO : Grem.connectedComponentMk ⟨⟨P_s, hPs_J⟩, hPs_NSD⟩ ≠ U_O := by
        intro hcc
        have h := ((hExpL_prop ⟨vO, hvO_J⟩ hvO_Exp hvO_NSD).2 ⟨⟨P_s, hPs_J⟩, hPs_NSD⟩ hcc).1 hPs_fixL
        exact hPs_ne_vO h
      -- Now instantiate with `fl = fun _ => true` (right-exposing) to get `P_e ∉ SD` and `cc(P_e) ≠ U_O`!
      set P_e := fdPathEnd hfd P_s
      have hPe_W : P_e ∈ W := by
        have hst := (Finset.mem_filter.mp hPs_S).2
        have hpos := fdPathLen_pos hfd hPs_W hst
        exact fdWalk_mem hfd hPs_W _ _ (fdPathAt_spec hfd hPs_W hst (by omega))
      have hPe_J : P_e ∈ J := hWJ hPe_W
      have hPe_ND : (⟨P_e, hPe_J⟩ : J) ∉ DJ := fun h => (activeSet_mem_iff.mp hPe_W).2 ((hDSD_mem _).mpr h)
      obtain ⟨OddCycR, mateR, hOCR, _, hOCallR, hinvR, hDfixR, hadjR, _, hfixR⟩ :=
        hmatch_for (fun _ => true)
      have hO_in_R : O ∈ OddCycR := by
        obtain ⟨O', hO'R, hO'mem⟩ := hOCallR O.card fO hOodd hOge3 hfOinj hfOarr
        have hO'eq : O' = O := by
          obtain ⟨h'W, h'odd, h'ge3, f', hf'inj, hf'O, hf'arr⟩ := hOCR O' hO'R
          obtain ⟨O'', hO''L, hO''mem⟩ := hOCall O'.card f' h'odd h'ge3 hf'inj hf'arr
          rw [hOC_eq, Finset.mem_singleton] at hO''L
          subst O''
          have hsub1 : O ⊆ O' := fun x hx => by
            have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
              (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
              (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hx)
            exact hO'mem r
          have hsub2 : O' ⊆ O := fun x hx => by
            have himg : Finset.univ.image f' = O' := Finset.eq_of_subset_of_card_le
              (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hf'O r)
              (by rw [Finset.card_image_of_injective _ hf'inj, Finset.card_univ, Fintype.card_fin])
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hx)
            exact hO''mem r
          exact Finset.Subset.antisymm hsub2 hsub1
        exact hO'eq ▸ hO'R
      have hOCR_eq : OddCycR = {O} := by
        refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hO_in_R)
        intro O' hO'R
        obtain ⟨h'W, h'odd, h'ge3, f', hf'inj, hf'O, hf'arr⟩ := hOCR O' hO'R
        obtain ⟨O'', hO''L, hO''mem⟩ := hOCall O'.card f' h'odd h'ge3 hf'inj hf'arr
        rw [hOC_eq, Finset.mem_singleton] at hO''L
        subst O''
        obtain ⟨O''', hO'''R, hO'''mem⟩ := hOCallR O.card fO hOodd hOge3 hfOinj hfOarr
        have hsub : O' ⊆ O := fun x hx => by
          have himg : Finset.univ.image f' = O' := Finset.eq_of_subset_of_card_le
            (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hf'O r)
            (by rw [Finset.card_image_of_injective _ hf'inj, Finset.card_univ, Fintype.card_fin])
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hx)
          exact hO''mem r
        have hsup : O ⊆ O' := by
          -- Both are orbits of the same functional digraph, so intersecting implies equal!
          obtain ⟨r0, hr0⟩ : ∃ r0, fO r0 ∈ O' := by
            have hne' : O'.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨x, hx⟩ := hne'
            have hxO : x ∈ O := hsub hx
            have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
              (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
              (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
            obtain ⟨r0, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hxO)
            exact ⟨r0, hx⟩
          have hstep_O' : ∀ x ∈ O', ∀ y, shiftArrow K {q} J F t x y → y ∈ O' := by
            intro x hx y hxy
            have himg : Finset.univ.image f' = O' := Finset.eq_of_subset_of_card_le
              (fun z hz => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz; exact hf'O r)
              (by rw [Finset.card_image_of_injective _ hf'inj, Finset.card_univ, Fintype.card_fin])
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hx)
            have : y = f' (finSucc r) := hdg.2.2.2.2.1 t ht (f' r) y _ hxy (hf'arr r)
            exact this ▸ hf'O (finSucc r)
          have hall_fO : ∀ n : ℕ, fO ⟨(r0.1 + n) % O.card, Nat.mod_lt _ (by omega)⟩ ∈ O' := by
            intro n; induction n with
            | zero => simpa [Nat.mod_eq_of_lt r0.2] using hr0
            | succ n ih =>
              have hs_eq : finSucc (⟨(r0.1 + n) % O.card, Nat.mod_lt _ (by omega)⟩ : Fin O.card) =
                  ⟨(r0.1 + (n + 1)) % O.card, Nat.mod_lt _ (by omega)⟩ := by
                ext; simp [finSucc, Nat.add_assoc]
              exact hstep_O' _ ih _ (hs_eq ▸ hfOarr _)
          intro x hxO
          have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
            (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
            (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hxO)
          have hmod : (r0.1 + (r.1 + O.card - r0.1)) % O.card = r.1 := by
            have : r0.1 + (r.1 + O.card - r0.1) = O.card + r.1 := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt r.2]
          have hmem := hall_fO (r.1 + O.card - r0.1)
          convert hmem using 2; ext; exact hmod.symm
        exact Finset.mem_singleton.mpr (Finset.Subset.antisymm hsub hsup)
      have hbarR := involution_matching_barrier J0 SD DJ hDJ_sub mateR hinvR hDfixR hadjR
      let ExpOutR := Finset.univ.filter (fun x : J => x ∉ SD ∧ mateR x = x)
      have hExpOutR_le : ExpOutR.card ≤ 2 := by
        have hsub : ExpOutR ⊆ {⟨P_e, hPe_J⟩, ⟨vO, hvO_J⟩} := by
          intro x hx
          obtain ⟨_, hxNSD, hfx⟩ := Finset.mem_filter.mp hx
          have hxND : x ∉ DJ := fun h => hxNSD (hDJ_sub h)
          rcases (hfixR x hxND).mp hfx with ⟨s, hs, heq⟩ | ⟨O', hO', heq⟩
          · rw [hPs_eq, Finset.mem_singleton] at hs; subst hs
            exact Finset.mem_insert.mpr (Or.inl (Subtype.ext (by simpa [P_e] using heq)))
          · rw [hOCR_eq, Finset.mem_singleton] at hO'; subst hO'
            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext heq)))
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      have htightR_eq : oddComponentsCount (J0.induce {w : J | w ∉ SD}) =
          ExpOutR.card + (SD.card - DJ.card) := by
        have h1 : oddComponentsCount (J0.induce {w : J | w ∉ SD}) +
            (SD.filter (fun x : J => x ∉ DJ ∧ mateR x = x)).card ≤
            ExpOutR.card + (SD.card - DJ.card) := hbarR.1
        rw [hDJ_card] at h1 ⊢
        omega
      obtain ⟨_, hMatR_SD, hExpR_prop, _⟩ := hbarR.2 htightR_eq
      have hPe_fixR : mateR ⟨P_e, hPe_J⟩ = ⟨P_e, hPe_J⟩ :=
        (hfixR _ hPe_ND).mpr (Or.inl ⟨P_s, hPs_mem, by simp [P_e]⟩)
      have hPe_NSD : (⟨P_e, hPe_J⟩ : J) ∉ SD := fun hSD =>
        (hMatR_SD ⟨P_e, hPe_J⟩ hSD hPe_ND).1 hPe_fixR
      have hvO_ExpR : (⟨vO, hvO_J⟩ : J) ∈ ExpOutR :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvO_NSD,
          (hfixR _ hvO_ND).mpr (Or.inr ⟨O, hO_in_R, rfl⟩)⟩
      have hPe_ne_vO : (⟨P_e, hPe_J⟩ : J) ≠ ⟨vO, hvO_J⟩ := by
        intro heq
        have hPeq : P_e = vO := congrArg Subtype.val heq
        have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
          (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
          (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
        obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (himg.symm ▸ hvO_O)
        have hst := (Finset.mem_filter.mp hPs_S).2
        have harr_v := hfOarr r
        rw [hr, ← hPeq] at harr_v
        exact fdPathAt_end hfd hPs_W hst _ harr_v
      have hPe_ne_UO : Grem.connectedComponentMk ⟨⟨P_e, hPe_J⟩, hPe_NSD⟩ ≠ U_O := by
        intro hcc
        have h := ((hExpR_prop ⟨vO, hvO_J⟩ hvO_ExpR hvO_NSD).2 ⟨⟨P_e, hPe_J⟩, hPe_NSD⟩ hcc).1 hPe_fixR
        exact hPe_ne_vO h
      -- Now apply `pivotal_good_net_bound` + `sparse_role_budget` with `UnchGood = {(P_s, true), (P_e, false)}`!
      have hChg_mateL : ∀ e ∈ chargingArrows ρ, ρ.termS e = t →
          ∀ (h1 : e.2.2 ∈ J) (h2 : e.2.1 ∈ J),
            mateL ⟨e.2.2, h1⟩ = ⟨e.2.1, h2⟩ ∧ mateL ⟨e.2.1, h2⟩ = ⟨e.2.2, h1⟩ := by
        intro e heC het h1 h2
        have h2vt : isTwoVertexPath K {q} J F t e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
        have hsS : e.2.2 ∈ Starts := Finset.mem_filter.mpr ⟨h2vt.1.2.1, h2vt.2.1⟩
        have hsC : e.2.2 ∈ ChgStarts := Finset.mem_filter.mpr ⟨hsS, e, heC, het, rfl⟩
        have hlen2 : fdPathLen hfd e.2.2 = 2 := hChg_len2 e.2.2 hsC
        have hend_eq : fdPathEnd hfd e.2.2 = e.2.1 := by
          have hspec := fdPathAt_spec hfd h2vt.1.2.1 h2vt.2.1 (k := 1) (by omega)
          have h1w : fdWalk (shiftArrow K {q} J F t) e.2.2 1 = some e.2.1 := by
            simp [fdWalk, (fdNext_eq_some hfd).mpr h2vt.1]
          have := Option.some.inj (hspec.symm.trans h1w)
          simpa [fdPathEnd, hlen2] using this
        have ⟨hm1, hm2⟩ := h2mL e.2.2 hsS hlen2 h1 (hend_eq.symm ▸ h2)
        simpa [hend_eq] using And.intro hm1 hm2
      let GoodVerts : Finset (Fin d → ℝ) := J.filter (fun x =>
        ∃ (hx : x ∈ J) (hxN : (⟨x, hx⟩ : J) ∉ SD), Grem.connectedComponentMk ⟨⟨x, hx⟩, hxN⟩ ≠ U_O)
      let GoodRoles := ((J ×ˢ ({false, true} : Finset Bool)).filter (fun r => hasRole K {q} J F t r)).filter
        (fun r => r.1 ∈ GoodVerts)
      let UnchGood : Finset (Role d) := {(P_s, true), (P_e, false)}
      have hUnch_card : UnchGood.card = 2 := Finset.card_pair (by simp)
      have hnet := pivotal_good_net_bound hd hK hJ hq hqJ hTF hF hs.1 ρ ht SD
        (fun x hx => by
          simp only [SD, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with ((hB | (rfl | rfl)) | hXD)
          · exact Or.inl hB
          · exact Or.inr (Or.inl huD)
          · exact Or.inr (Or.inl hvD)
          · exact Or.inr (Or.inr (hXDX hXD)))
        (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx))
        (fun x hx => hDJ_sub ((hDSD_mem x).mp hx))
        U_O
        (fun e heC het h1 h2 ⟨h1SD, h2SD⟩ => by
          have h1ND : (⟨e.2.2, h1⟩ : J) ∉ DJ := fun h =>
            (activeSet_mem_iff.mp (het ▸ (Finset.mem_filter.mp heC).2).1.2.1).2 ((hDSD_mem _).mpr h)
          have hnot := (hMatL_SD ⟨e.2.2, h1⟩ h1SD h1ND).2
          rw [(hChg_mateL e heC het h1 h2).1] at hnot
          exact hnot h2SD)
        (fun e heC het h1 h2 h1SD h2NSD hcc => by
          have h := ((hExpL_prop ⟨vO, hvO_J⟩ hvO_Exp hvO_NSD).2 ⟨⟨e.2.1, h2⟩, h2NSD⟩ hcc).2
          rw [(hChg_mateL e heC het h1 h2).2] at h
          exact h h1SD)
        (fun e heC het h1 h2 h2SD h1NSD hcc => by
          have h := ((hExpL_prop ⟨vO, hvO_J⟩ hvO_Exp hvO_NSD).2 ⟨⟨e.2.2, h1⟩, h1NSD⟩ hcc).2
          rw [(hChg_mateL e heC het h1 h2).1] at h
          exact h h2SD)
        UnchGood
        (fun r hr => by
          rcases Finset.mem_insert.mp hr with rfl | h2
          · refine ⟨⟨hPs_J, Or.inr ⟨hPs_W, (Finset.mem_filter.mp hPs_S).2⟩⟩,
              ⟨hPs_J, hPs_NSD, hPs_ne_UO⟩, ?_⟩
            rintro ⟨e, heC, het, ⟨_, hEq⟩ | ⟨hF', _⟩⟩
            · have hsC : P_s ∈ ChgStarts := Finset.mem_filter.mpr ⟨hPs_S, e, heC, het, hEq.symm⟩
              exact Finset.disjoint_left.mp hOdd_disj_Chg hPs_mem hsC
            · exact Bool.noConfusion hF'
          · rw [Finset.mem_singleton.mp h2]
            refine ⟨⟨hPe_J, Or.inr ⟨hPe_W, fdPathAt_end hfd hPs_W (Finset.mem_filter.mp hPs_S).2⟩⟩,
              ⟨hPe_J, hPe_NSD, hPe_ne_UO⟩, ?_⟩
            rintro ⟨e, heC, het, ⟨hT', _⟩ | ⟨_, hEq⟩⟩
            · exact Bool.noConfusion hT'
            · have h2vt : isTwoVertexPath K {q} J F t e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
              have he22S : e.2.2 ∈ Starts := Finset.mem_filter.mpr ⟨h2vt.1.2.1, h2vt.2.1⟩
              have he22C : e.2.2 ∈ ChgStarts := Finset.mem_filter.mpr ⟨he22S, e, heC, het, rfl⟩
              have hlen2 := hChg_len2 e.2.2 he22C
              have hend2 : fdPathEnd hfd e.2.2 = e.2.1 := by
                have hspec := fdPathAt_spec hfd h2vt.1.2.1 h2vt.2.1 (k := 1) (by omega)
                have h1w : fdWalk (shiftArrow K {q} J F t) e.2.2 1 = some e.2.1 := by
                  simp [fdWalk, (fdNext_eq_some hfd).mpr h2vt.1]
                simpa [fdPathEnd, hlen2] using Option.some.inj (hspec.symm.trans h1w)
              have hst1 := (Finset.mem_filter.mp hPs_S).2
              have hpos1 := fdPathLen_pos hfd hPs_W hst1
              have hEqS := (fdPathAt_disjoint hfd hPs_W hst1 h2vt.1.2.1 h2vt.2.1
                (by omega) (by omega) (hEq.trans hend2.symm)).1
              rw [hEqS] at hPs_mem
              exact Finset.disjoint_left.mp hOdd_disj_Chg hPs_mem he22C)
      -- Show `GoodRoles` is disjoint from `ExtArrows.image ρ.extRole`:
      -- every `e ∈ St` lies on `O ⊆ U_O`, and `extRole e` is `H[J]`-adjacent (hence `J0`-adjacent) to `e.2.1` or `e.2.2`!
      have hO_cc_UO : ∀ x ∈ O, ∀ (hxJ : x ∈ J) (hxN : (⟨x, hxJ⟩ : J) ∉ SD),
          Grem.connectedComponentMk ⟨⟨x, hxJ⟩, hxN⟩ = U_O := by
        have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
          (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
          (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
        have hstep : ∀ r : Fin O.card,
            Grem.connectedComponentMk ⟨⟨fO r, hWJ (hOW (hfOO r))⟩, hO_avoid (fO r) (hfOO r) _⟩ =
            Grem.connectedComponentMk ⟨⟨fO (finSucc r), hWJ (hOW (hfOO (finSucc r)))⟩,
              hO_avoid (fO (finSucc r)) (hfOO (finSucc r)) _⟩ := by
          intro r
          apply cc_adj
          have hH := hdg.2.2.2.2.2 t ht _ _ (hfOarr r)
          show J0.Adj _ _
          cases useLJ
          · exact hH
          · exact Or.inl ⟨hH.1, hH.2 q (Finset.mem_singleton_self q)⟩
        have hall : ∀ (r₁ r₂ : Fin O.card),
            Grem.connectedComponentMk ⟨⟨fO r₁, hWJ (hOW (hfOO r₁))⟩, hO_avoid (fO r₁) (hfOO r₁) _⟩ =
            Grem.connectedComponentMk ⟨⟨fO r₂, hWJ (hOW (hfOO r₂))⟩, hO_avoid (fO r₂) (hfOO r₂) _⟩ := by
          have h0 : ∀ n : ℕ, (hn : n < O.card) →
              Grem.connectedComponentMk ⟨⟨fO ⟨0, by omega⟩, hWJ (hOW (hfOO _))⟩, hO_avoid _ (hfOO _) _⟩ =
              Grem.connectedComponentMk ⟨⟨fO ⟨n, hn⟩, hWJ (hOW (hfOO _))⟩, hO_avoid _ (hfOO _) _⟩ := by
            intro n; induction n with
            | zero => intro _; rfl
            | succ n ih =>
              intro hn
              have h1 := ih (by omega)
              have h2 := hstep ⟨n, by omega⟩
              have hs_eq : finSucc (⟨n, by omega⟩ : Fin O.card) = ⟨n + 1, hn⟩ := by
                ext; simp [finSucc, Nat.mod_eq_of_lt hn]
              rw [hs_eq] at h2
              exact h1.trans h2
          intro r₁ r₂
          exact (h0 r₁.1 r₁.2).symm.trans (h0 r₂.1 r₂.2)
        obtain ⟨rv, _, hrv⟩ := Finset.mem_image.mp (himg.symm ▸ hvO_O)
        intro x hxO hxJ hxN
        obtain ⟨rx, _, hrx⟩ := Finset.mem_image.mp (himg.symm ▸ hxO)
        have h1 := hall rx rv
        have he1 : (⟨⟨fO rx, hWJ (hOW (hfOO rx))⟩, hO_avoid (fO rx) (hfOO rx) _⟩ : {w : J // w ∉ SD}) =
            ⟨⟨x, hxJ⟩, hxN⟩ := Subtype.ext (Subtype.ext hrx)
        have he2 : (⟨⟨fO rv, hWJ (hOW (hfOO rv))⟩, hO_avoid (fO rv) (hfOO rv) _⟩ : {w : J // w ∉ SD}) =
            ⟨⟨vO, hvO_J⟩, hvO_NSD⟩ := Subtype.ext (Subtype.ext hrv)
        show Grem.connectedComponentMk ⟨⟨x, hxJ⟩, hxN⟩ = Grem.connectedComponentMk ⟨⟨vO, hvO_J⟩, hvO_NSD⟩
        rw [← he1, ← he2]
        exact h1
      have hGood_disj_ext : ∀ e ∈ selectedArrows K q J F B X, e.1 = t →
          ¬ isTwoVertexPath K {q} J F (ρ.termS e) e.2.2 e.2.1 → ρ.extRole e ∉ GoodRoles := by
        intro e heS het henc hrG
        obtain ⟨_, _, _, k, f, r₀, hfcyc, hfarr, he1, he2, _⟩ := Finset.mem_filter.mp heS
        obtain ⟨O', hO'L, hO'mem⟩ := hOCall k (fun r => (f r).1) hfcyc.1 hfcyc.2.1
          (fun r₁ r₂ h => hfcyc.2.2.1 (Subtype.ext h)) (fun r => het ▸ hfarr r)
        rw [hOC_eq, Finset.mem_singleton] at hO'L
        subst O'
        have he1O : e.2.1 ∈ O := he1 ▸ hO'mem r₀
        have he2O : e.2.2 ∈ O := he2 ▸ hO'mem (finSucc r₀)
        have hrGV : (ρ.extRole e).1 ∈ GoodVerts := (Finset.mem_filter.mp hrG).2
        obtain ⟨_, hrJ, hrN, hrU⟩ := Finset.mem_filter.mp hrGV
        have hex := ρ.ext_spec e heS henc
        cases hrb : (ρ.extRole e).2
        · simp only [hrb, ↓reduceIte] at hex
          have hH : (unblockedGraph K {q} J).Adj ⟨(ρ.extRole e).1, hrJ⟩ ⟨e.2.2, hWJ (hOW he2O)⟩ :=
            ⟨hex.2.2.2.2.2.1, hex.2.2.2.2.2.2.1⟩
          have hadjG : Grem.Adj ⟨⟨(ρ.extRole e).1, hrJ⟩, hrN⟩
              ⟨⟨e.2.2, hWJ (hOW he2O)⟩, hO_avoid e.2.2 he2O _⟩ := by
            show J0.Adj _ _; cases useLJ
            · exact hH
            · exact Or.inl ⟨hH.1, hH.2 q (Finset.mem_singleton_self q)⟩
          exact hrU ((cc_adj hadjG).trans (hO_cc_UO e.2.2 he2O _ _))
        · simp only [hrb, Bool.true_eq_false, ↓reduceIte] at hex
          have hH : (unblockedGraph K {q} J).Adj ⟨e.2.1, hWJ (hOW he1O)⟩ ⟨(ρ.extRole e).1, hrJ⟩ :=
            ⟨hex.2.2.2.2.2.1, hex.2.2.2.2.2.2.1⟩
          have hadjG : Grem.Adj ⟨⟨e.2.1, hWJ (hOW he1O)⟩, hO_avoid e.2.1 he1O _⟩
              ⟨⟨(ρ.extRole e).1, hrJ⟩, hrN⟩ := by
            show J0.Adj _ _; cases useLJ
            · exact hH
            · exact Or.inl ⟨hH.1, hH.2 q (Finset.mem_singleton_self q)⟩
          exact hrU ((cc_adj hadjG).symm.trans (hO_cc_UO e.2.1 he1O _ _))
      have hbud := sparse_role_budget hd hK hJ hq hqJ hTF hF
        (fun e he => selected_selectable e he) ρ ht GoodRoles ∅
        (Finset.filter_subset _ _) (Finset.empty_subset _)
        hGood_disj_ext (fun _ _ _ _ => Finset.notMem_empty _)
        (Finset.disjoint_empty_left _)
        (fun _ _ _ => ⟨fun _ _ _ => Finset.notMem_empty _, fun _ _ _ => Finset.notMem_empty _⟩)
        2 (hUnch_card ▸ hnet)
      refine ⟨hg1, ?_⟩
      change St.card + 0 + 2 ≤ sent ρ t + 2 * (D.card + uncharged ρ t) at hbud
      omega
  exact ⟨hroles, hone, htwo⟩

private theorem sparse_pointwise_balance (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {J F : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hJ : (J : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqJ : q ∉ J)
    (hTF : IsTriangleFree (compatGraph K J))
    (hEven : Even J.card) (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    {useLJ : Bool} {B X : Finset J}
    (hs : IsSparseBarrier K q J useLJ B X)
    (ρ : RolesAssignment K {q} J F (selectedArrows K q J F B X))
    (t : Fin d → ℝ) (ht : t ∈ F) :
    (inactiveSet K {q} J t).card ≤ uncharged ρ t + sent ρ t := by
  by_cases h : uncharged ρ t < (inactiveSet K {q} J t).card
  · obtain ⟨hroles, hone, htwo⟩ :=
      sparse_role_estimates hd hK hJ hq hqJ hTF hEven hF hs ρ t ht h
    exact local_balance_arithmetic _ _ _ _ (inactive_le_two hTF q t) hroles hone htwo
  · omega

private theorem sparse_sample_identity (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {C J F : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqC : q ∉ C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hJC : J ⊆ C) (hEven : Even J.card)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    {useLJ : Bool} {B X : Finset J}
    (hs : IsSparseBarrier K q J useLJ B X)
    (ρ : RolesAssignment K {q} J F (selectedArrows K q J F B X)) :
    2 * (activeOutputs K C q J F).card =
      J.card * F.card + ∑ t ∈ F, gain ρ t := by
  have hJ : (J : Set (Fin d → ℝ)) ⊆ frontier K := fun _ hx => hC (hJC hx)
  have hqJ : q ∉ J := fun h => hqC (hJC h)
  have hQ : (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K := by
    simpa using hq
  have hdis : Disjoint ({q} : Finset (Fin d → ℝ)) J := by simp [hqJ]
  have htfJ := triangle_free_subset hJC hTF
  have hdg := lemma_midpoint_digraph hd hK hQ hJ hdis htfJ hF
  have hpoint (t : Fin d → ℝ) (ht : t ∈ F) :
      (activeSet K {q} J t).card + numDirectedPaths K {q} J F t + sent ρ t =
        J.card + gain ρ t + received ρ t := by
    have h1 := active_inactive_card K q J t
    have h2 := received_le_paths ρ (hdg.2.2.2.2.1 t ht)
    have h3 := sparse_pointwise_balance hd hK hJ hq hqJ htfJ hEven hF hs ρ t ht
    unfold gain uncharged at *
    omega
  have hsum := Finset.sum_congr (s₁ := F) (s₂ := F) rfl hpoint
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hflow := sent_eq_received ρ (fun e he => selected_selectable e he)
  have hcount := two_mul_activeOutputs_eq hd hK hQ hJ hdis htfJ hF
  rw [Finset.sum_add_distrib] at hcount
  have hconst : (∑ _t ∈ F, J.card) = J.card * F.card := by
    simp [Nat.mul_comm]
  rw [outputs_eq_gen hJC]
  omega

private theorem sparse_assignment (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {C J F : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqC : q ∉ C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hJC : J ⊆ C) (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (B X : Finset J) :
    Nonempty (RolesAssignment K {q} J F (selectedArrows K q J F B X)) := by
  have hJ : (J : Set (Fin d → ℝ)) ⊆ frontier K := fun _ hx => hC (hJC hx)
  have hqJ : q ∉ J := fun h => hqC (hJC h)
  have hQ : (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K := by
    simpa using hq
  have hdis : Disjoint ({q} : Finset (Fin d → ℝ)) J := by simp [hqJ]
  exact lemma_roles hd hK hQ hJ hdis (triangle_free_subset hJC hTF) hF _
    (fun e he => selected_selectable e he)

/-- Connectivity-free weak bound for an even-order sparse barrier. -/
theorem prop_sparse_weak_general (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqC : q ∉ C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hJC : J ⊆ C) (hEven : Even J.card)
    {useLJ : Bool} {B X : Finset J}
    (hSparse : IsSparseBarrier K q J useLJ B X) :
    WeakComponentBound K C q J := by
  intro F hF
  obtain ⟨ρ⟩ := sparse_assignment hd hK hC hq hqC hTF hJC hF B X
  have heq := sparse_sample_identity hd hK hC hq hqC hTF hJC hEven hF hSparse ρ
  have hle : J.card * F.card ≤ 2 * (activeOutputs K C q J F).card := by omega
  have hreal : (J.card : ℝ) * (F.card : ℝ) ≤
      2 * ((activeOutputs K C q J F).card : ℝ) := by exact_mod_cast hle
  linarith

private noncomputable def exclusivePairs (K : Set (Fin d → ℝ))
    (C : Finset (Fin d → ℝ)) (q : Fin d → ℝ)
    (J F : Finset (Fin d → ℝ)) (Ω : Set (Fin d → ℝ)) :=
  (F ×ˢ J).filter (fun p =>
    p.1 ∈ Ω ∧
    p.2 ∉ activeSet K {q} C p.1 ∧
    p.1 + p.2 ∉ interior K + (((insert q C).erase p.2 :
      Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))

private theorem exclusive_collision {K : Set (Fin d → ℝ)}
    {C J F : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    {Ω : Set (Fin d → ℝ)}
    (hJC : J ⊆ C) (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    {p p' : (Fin d → ℝ) × (Fin d → ℝ)}
    (hp : p ∈ exclusivePairs K C q J F Ω) (hp' : p' ∈ F ×ˢ J)
    (heq : p.1 + p.2 = p'.1 + p'.2) : p = p' := by
  obtain ⟨_, _, _, hex⟩ := Finset.mem_filter.mp hp
  obtain ⟨ht, hi⟩ := Finset.mem_product.mp hp'
  have hi' : p'.2 = p.2 := by
    by_contra hne
    exact hex ⟨p'.1, hF ht, p'.2, Finset.mem_erase.mpr
      ⟨hne, Finset.mem_insert_of_mem (hJC hi)⟩, heq.symm⟩
  rw [hi'] at heq
  exact Prod.ext (add_right_cancel heq) hi'.symm

private theorem exclusive_union_card {K : Set (Fin d → ℝ)}
    {C J F : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    {Ω : Set (Fin d → ℝ)}
    (hJC : J ⊆ C) (hF : (F : Set (Fin d → ℝ)) ⊆ interior K) :
    (activeOutputs K C q J F ∪ exclusiveInactiveOutputs K C q J F Ω).card =
      (activeOutputs K C q J F).card + (exclusivePairs K C q J F Ω).card := by
  have heq_img : exclusiveInactiveOutputs K C q J F Ω =
      (exclusivePairs K C q J F Ω).image (fun p => p.1 + p.2) := by
    ext x
    simp only [exclusiveInactiveOutputs, exclusivePairs, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product]
    constructor
    · rintro ⟨p, ⟨hp, h1, h2, h3⟩, rfl⟩
      refine ⟨p, ⟨hp, h1, h2, ?_⟩, rfl⟩
      convert h3 using 2; ext y; simp [Finset.mem_erase, Finset.mem_insert]
    · rintro ⟨p, ⟨hp, h1, h2, h3⟩, rfl⟩
      refine ⟨p, ⟨hp, h1, h2, ?_⟩, rfl⟩
      convert h3 using 2; ext y; simp [Finset.mem_erase, Finset.mem_insert]
  have hinj : Set.InjOn (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 + p.2)
      (exclusivePairs K C q J F Ω : Set _) := by
    intro p hp p' hp' heq
    exact exclusive_collision hJC hF hp (Finset.mem_filter.mp hp').1 heq
  have hdis : Disjoint (activeOutputs K C q J F)
      (exclusiveInactiveOutputs K C q J F Ω) := by
    rw [Finset.disjoint_left, heq_img]
    intro x hx hy
    obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hy
    simp only [activeOutputs, Finset.mem_image, Finset.mem_filter] at hx
    obtain ⟨p', ⟨hp'1, hp'2⟩, hp'x⟩ := hx
    have hpp' := exclusive_collision hJC hF hp hp'1 (hpx.trans hp'x.symm)
    subst p'
    exact (Finset.mem_filter.mp hp).2.2.1 hp'2
  rw [Finset.card_union_of_disjoint hdis, heq_img, Finset.card_image_of_injOn hinj]

private def PatchAccounting (K : Set (Fin d → ℝ))
    (C : Finset (Fin d → ℝ)) (q : Fin d → ℝ)
    (J : Finset (Fin d → ℝ)) (B X : Finset J) : Prop :=
  ∃ Ω : Set (Fin d → ℝ), IsOpen Ω ∧ Ω ⊆ interior K ∧ Ω.Nonempty ∧
    ∀ F : Finset (Fin d → ℝ), (F : Set (Fin d → ℝ)) ⊆ interior K →
      ∀ ρ : RolesAssignment K {q} J F (selectedArrows K q J F B X),
        (F.filter (fun t => t ∈ Ω)).card ≤
          (exclusivePairs K C q J F Ω).card +
            (J.card + 2) * ∑ t ∈ F, gain ρ t

private theorem strict_gain_of_accounting (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqC : q ∉ C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hJC : J ⊆ C) (hEven : Even J.card)
    {useLJ : Bool} {B X : Finset J}
    (hs : IsSparseBarrier K q J useLJ B X)
    (hpatch : PatchAccounting K C q J B X) :
    ∃ Ω : Set (Fin d → ℝ), IsOpen Ω ∧ Ω ⊆ interior K ∧ Ω.Nonempty ∧
      ∃ c : ℝ, 0 < c ∧
        ∀ F : Finset (Fin d → ℝ), (F : Set (Fin d → ℝ)) ⊆ interior K →
          ((J.card : ℝ) / 2) * (F.card : ℝ) + c * ((F.filter (fun t => t ∈ Ω)).card : ℝ) ≤
            ((activeOutputs K C q J F ∪ exclusiveInactiveOutputs K C q J F Ω).card : ℝ) := by
  obtain ⟨Ω, ho, hsub, hne, hacc⟩ := hpatch
  let N := J.card + 2
  have hN : 0 < (N : ℝ) := by
    have : 0 < N := by unfold N; omega
    exact_mod_cast this
  refine ⟨Ω, ho, hsub, hne, 1 / (2 * (N : ℝ)), by positivity, ?_⟩
  intro F hF
  obtain ⟨ρ⟩ := sparse_assignment hd hK hC hq hqC hTF hJC hF B X
  have hid := sparse_sample_identity hd hK hC hq hqC hTF hJC hEven hF hs ρ
  have hcount := hacc F hF ρ
  let P := (F.filter (fun t => t ∈ Ω)).card
  let E := (exclusivePairs K C q J F Ω).card
  let A := (activeOutputs K C q J F).card
  let G := ∑ t ∈ F, gain ρ t
  have hcount' : P ≤ E + N * G := hcount
  have hid' : 2 * A = J.card * F.card + G := hid
  have hE : E ≤ N * (2 * E) := by
    have hn : 1 ≤ N := by unfold N; omega
    exact (show E ≤ 2 * E by omega).trans
      (by simpa using Nat.mul_le_mul_right (2 * E) hn)
  have hnat : P + N * (J.card * F.card) ≤ N * (2 * (A + E)) := by
    calc
      _ ≤ (E + N * G) + N * (J.card * F.card) := Nat.add_le_add_right hcount' _
      _ ≤ (N * (2 * E) + N * G) + N * (J.card * F.card) := by
        exact Nat.add_le_add_right (Nat.add_le_add_right hE _) _
      _ = N * (2 * (A + E)) := by
        rw [← Nat.mul_add, ← Nat.mul_add]
        congr 1
        omega
  have hreal : (P : ℝ) + (N : ℝ) * ((J.card : ℝ) * (F.card : ℝ)) ≤
      (N : ℝ) * (2 * ((A : ℝ) + (E : ℝ))) := by exact_mod_cast hnat
  rw [exclusive_union_card hJC hF, Nat.cast_add]
  have hgoal : (J.card : ℝ) / 2 * (F.card : ℝ) + 1 / (2 * (N : ℝ)) * (P : ℝ) ≤
      (A : ℝ) + (E : ℝ) := by
    rw [one_div, ← div_eq_inv_mul, add_comm, ← le_sub_iff_add_le,
      div_le_iff₀ (by positivity : 0 < 2 * (N : ℝ))]
    linarith
  simpa [N, P, A, E] using hgoal

end SampleCounting

private theorem odd_cycle_length_five
    {K : Set (Fin d → ℝ)} {R : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hTF : IsTriangleFree (compatGraph K R))
    {k : ℕ} {f : Fin k → R}
    (hf : IsOddCycleMap (unblockedGraph K {q} R) k f) : 5 ≤ k := by
  by_contra h
  obtain ⟨ho, hk, _, he⟩ := hf
  obtain ⟨n, hn⟩ := ho
  have hn1 : n = 1 := by omega
  subst hn1
  have hk3 : k = 3 := by omega
  subst hk3
  have h01 : AreCompatible K (f 0).1 (f 1).1 := by
    have h := (he 0).1
    rw [show finSucc (0 : Fin 3) = 1 by decide] at h
    exact h
  have h12 : AreCompatible K (f 1).1 (f 2).1 := by
    have h := (he 1).1
    rw [show finSucc (1 : Fin 3) = 2 by decide] at h
    exact h
  have h20 : AreCompatible K (f 2).1 (f 0).1 := by
    have h := (he 2).1
    rw [show finSucc (2 : Fin 3) = 0 by decide] at h
    exact h
  exact hTF (f 0) (f 1) (f 2) h01 h12 (compat_symm h20)

private theorem step3_sparse_barrier
    {K : Set (Fin d → ℝ)} {R : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hTF : IsTriangleFree (compatGraph K R))
    (hOddL : 2 ≤ oddComponentsCount (supportedUnblockedGraph K q R)) :
    IsSparseBarrier K q R true ∅ ∅ := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro u v huv
    refine ⟨∅, by simp, ?_⟩
    let L := supportedUnblockedGraph K q R
    let S : Finset R := {u, v}
    have hne : u ≠ v := fun h => huv.1 (congrArg Subtype.val h)
    have hcard : S.card = 2 := by simp [S, hne]
    let e : {x : R // x ∉ S} → R := Subtype.val
    have he : Function.Injective e := Subtype.val_injective
    have hsize : Fintype.card R + 0 = Fintype.card {x : R // x ∉ S} + 2 := by
      have hc := card_compl_finset S
      rw [hcard] at hc
      rw [add_zero]
      convert hc.symm using 2
      congr 1
      exact Subsingleton.elim _ _
    have hmiss (x : R) (hx : x ∉ Set.range e) : x = u ∨ x = v := by
      have hxS : x ∈ S := by
        by_contra h
        exact hx ⟨⟨x, h⟩, rfl⟩
      simpa [S] using hxS
    have hadj : L.Adj u v := Or.inr huv
    have hbound := odd_count_delete L (L.induce {x : R | x ∉ S}) e he
      (fun _ _ h => h) (by
        intro x y hx hy hxy
        rcases hmiss x hx with rfl | rfl <;> rcases hmiss y hy with rfl | rfl
        · exact False.elim (hxy rfl)
        · exact hadj
        · exact hadj.symm
        · exact False.elim (hxy rfl)) 0 hsize
    have hgoal : S.card ≤ oddComponentsCount (L.induce {x : R | x ∉ S}) := by
      change 2 ≤ oddComponentsCount L at hOddL
      omega
    dsimp only
    convert hgoal using 1
    · congr 1; ext x; simp [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    · exact oddComponentsCount_induce_congr (by ext x; simp [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton])
  · intro k f hf _
    have hk := odd_cycle_length_five hTF hf
    simpa using hk
  · intro k f hf h
    obtain ⟨r, hr⟩ := h
    exact False.elim (Finset.notMem_empty _ hr)

section StrictnessHelpers

private lemma nd_union_singleton {K : Set (Fin d → ℝ)} {C : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hND : NonDomination K (insert q C) C) :
    NonDomination K (C ∪ {q}) C := by
  intro i hi a ha hai
  exact hND i hi a (by
    rcases Finset.mem_union.mp ha with h1 | h2
    · exact Finset.mem_insert_of_mem h1
    · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_insert_self _ _) hai

private lemma activeSet_mem_subset_iff {K : Set (Fin d → ℝ)} {C J : Finset (Fin d → ℝ)}
    {q t x : Fin d → ℝ} (hJC : J ⊆ C) (hxJ : x ∈ J) :
    x ∈ activeSet K {q} J t ↔ x ∈ activeSet K {q} C t := by
  rw [activeSet_mem_iff, activeSet_mem_iff]
  have h1 : x ∈ inactiveSet K {q} J t ↔ x ∈ inactiveSet K {q} C t := by
    simp [inactiveSet, hxJ, hJC hxJ]
  simp [hxJ, hJC hxJ, h1]

private lemma patch_inactive_exclusive {K : Set (Fin d → ℝ)}
    {C J F : Finset (Fin d → ℝ)} {q i j : Fin d → ℝ} {Ω : Set (Fin d → ℝ)}
    (hJC : J ⊆ C) (hiJ : i ∈ J) (hjJ : j ∈ J)
    (hP : PatchExclusionsHold K {q} C i j Ω)
    {t : Fin d → ℝ} (htF : t ∈ F) (htΩ : t ∈ Ω) :
    (i ∉ activeSet K {q} J t → (t, i) ∈ exclusivePairs K C q J F Ω) ∧
    (j ∉ activeSet K {q} J t → (t, j) ∈ exclusivePairs K C q J F Ω) := by
  have hset (x : Fin d → ℝ) : (((C ∪ {q}).erase x : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) =
      (((insert q C).erase x : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    ext y; simp [Finset.mem_erase, Finset.mem_union, Finset.mem_insert, or_comm]
  constructor
  · intro hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htF, hiJ⟩, htΩ,
      fun h => hi ((activeSet_mem_subset_iff hJC hiJ).mpr h), ?_⟩
    rw [← hset i]; exact (hP.2.2.2.1 t htΩ).1
  · intro hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨htF, hjJ⟩, htΩ,
      fun h => hj ((activeSet_mem_subset_iff hJC hjJ).mpr h), ?_⟩
    rw [← hset j]; exact (hP.2.2.2.1 t htΩ).2

private lemma patch_accounting_of_pointwise {K : Set (Fin d → ℝ)}
    {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ} {B X : Finset J}
    (Ω : Set (Fin d → ℝ)) (ho : IsOpen Ω) (hsub : Ω ⊆ interior K) (hne : Ω.Nonempty)
    (hpt : ∀ F : Finset (Fin d → ℝ), (F : Set (Fin d → ℝ)) ⊆ interior K →
      ∀ ρ : RolesAssignment K {q} J F (selectedArrows K q J F B X),
      ∀ t ∈ F, t ∈ Ω →
        (∃ u ∈ J, (t, u) ∈ exclusivePairs K C q J F Ω) ∨ 1 ≤ gain ρ t) :
    PatchAccounting K C q J B X := by
  classical
  refine ⟨Ω, ho, hsub, hne, fun F hF ρ => ?_⟩
  let FΩ := F.filter (fun t => t ∈ Ω)
  let F0 := FΩ.filter (fun t => gain ρ t = 0)
  let F1 := FΩ.filter (fun t => ¬ gain ρ t = 0)
  have hsp : F0.card + F1.card = FΩ.card := Finset.card_filter_add_card_filter_not _
  have hF0 : F0.card ≤ (exclusivePairs K C q J F Ω).card := by
    have hex : ∀ t ∈ F0, ∃ u ∈ J, (t, u) ∈ exclusivePairs K C q J F Ω := by
      intro t ht
      have htΩ := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
      have hg0 := (Finset.mem_filter.mp ht).2
      rcases hpt F hF ρ t htΩ.1 htΩ.2 with h | h
      · exact h
      · omega
    refine Finset.card_le_card_of_injOn
      (fun t => if h : t ∈ F0 then (t, Classical.choose (hex t h)) else (t, 0)) ?_ ?_
    · intro t ht
      change (if h : t ∈ F0 then (t, Classical.choose (hex t h)) else (t, 0)) ∈ exclusivePairs K C q J F Ω
      rw [dif_pos (Finset.mem_coe.mp ht)]; exact (Classical.choose_spec (hex t (Finset.mem_coe.mp ht))).2
    · intro t₁ h1 t₂ h2 heq
      change (if h : t₁ ∈ F0 then (t₁, Classical.choose (hex t₁ h)) else (t₁, 0)) =
        (if h : t₂ ∈ F0 then (t₂, Classical.choose (hex t₂ h)) else (t₂, 0)) at heq
      rw [dif_pos (Finset.mem_coe.mp h1), dif_pos (Finset.mem_coe.mp h2)] at heq
      exact congrArg Prod.fst heq
  have hF1 : F1.card ≤ ∑ t ∈ F, gain ρ t := by
    have hsubF : F1 ⊆ F := fun t ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
    calc F1.card = ∑ _t ∈ F1, (1 : ℕ) := by simp
      _ ≤ ∑ t ∈ F1, gain ρ t := Finset.sum_le_sum fun t ht => by
        have := (Finset.mem_filter.mp ht).2; omega
      _ ≤ ∑ t ∈ F, gain ρ t := Finset.sum_le_sum_of_subset hsubF
  have hmul : ∑ t ∈ F, gain ρ t ≤ (J.card + 2) * ∑ t ∈ F, gain ρ t :=
    Nat.le_mul_of_pos_left _ (by omega)
  change FΩ.card ≤ (exclusivePairs K C q J F Ω).card + (J.card + 2) * ∑ t ∈ F, gain ρ t
  omega

private lemma not_patch_accounting_witness {K : Set (Fin d → ℝ)}
    {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ} {B X : Finset J}
    (hnot : ¬ PatchAccounting K C q J B X)
    {Ω : Set (Fin d → ℝ)} (ho : IsOpen Ω) (hsub : Ω ⊆ interior K) (hne : Ω.Nonempty) :
    ∃ F : Finset (Fin d → ℝ), (F : Set (Fin d → ℝ)) ⊆ interior K ∧
      ∃ ρ : RolesAssignment K {q} J F (selectedArrows K q J F B X),
      ∃ t ∈ F, t ∈ Ω ∧ (∀ u ∈ J, (t, u) ∉ exclusivePairs K C q J F Ω) ∧ gain ρ t = 0 := by
  by_contra hall
  push_neg at hall
  apply hnot
  refine patch_accounting_of_pointwise Ω ho hsub hne fun F hF ρ t htF htΩ => ?_
  by_cases hex : ∃ u ∈ J, (t, u) ∈ exclusivePairs K C q J F Ω
  · exact Or.inl hex
  · push_neg at hex
    have hne0 := hall F hF ρ t htF htΩ hex
    exact Or.inr (by omega)

/-- Consequences of `PatchExclusionsHold K {q} C i j Ω` for roles, charging, extensions,
suppressions, and `deg_H(j)` at an active patch input `t ∈ F ∩ Ω`. -/
private lemma patch_exclusions_roles (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {C J F : Finset (Fin d → ℝ)} {q i j : Fin d → ℝ} {Ω : Set (Fin d → ℝ)}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqC : q ∉ C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hJC : J ⊆ C) (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    (hiJ : i ∈ J) (hjJ : j ∈ J)
    (hij : (unblockedGraph K {q} J).Adj ⟨i, hiJ⟩ ⟨j, hjJ⟩)
    (hP : PatchExclusionsHold K {q} C i j Ω)
    {B X : Finset J}
    (ρ : RolesAssignment K {q} J F (selectedArrows K q J F B X))
    {t : Fin d → ℝ} (htF : t ∈ F) (htΩ : t ∈ Ω)
    (hiW : i ∈ activeSet K {q} J t) (hjW : j ∈ activeSet K {q} J t) :
    isPathStart K {q} J F t i ∧
    isPathStart K {q} J F t j ∧
    (¬ ∃ e ∈ chargingArrows ρ, ρ.termS e = t ∧ e.2.2 = i) ∧
    (∀ e ∈ selectedArrows K q J F B X, e.1 = t →
      ¬ isTwoVertexPath K {q} J F (ρ.termS e) e.2.2 e.2.1 →
      ρ.extRole e ≠ (i, true) ∧ ρ.extRole e ≠ (j, true)) ∧
    (∀ e ∈ chargingArrows ρ, ρ.termS e = t →
      ∀ z, z ≠ e.2.1 → shiftArrow K {q} J F e.1 e.2.2 z → z ≠ i ∧ z ≠ j) ∧
    (∀ e ∈ chargingArrows ρ, ρ.termS e = t → e.2.2 = j →
      e.2.1 ≠ i ∧
      ∃ z : J, z.1 ≠ i ∧ z.1 ≠ e.2.1 ∧
        (unblockedGraph K {q} J).Adj ⟨j, hjJ⟩ z ∧
        shiftArrow K {q} J F e.1 j z.1) := by
  have hJ : (J : Set (Fin d → ℝ)) ⊆ frontier K := fun _ hx => hC (hJC hx)
  have hqJ : q ∉ J := fun h => hqC (hJC h)
  have hQ : (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K := by simpa using hq
  have hdis : Disjoint ({q} : Finset (Fin d → ℝ)) J := by simp [hqJ]
  have hTFJ : IsTriangleFree (compatGraph K J) := triangle_free_subset hJC hTF
  have hdg := lemma_midpoint_digraph hd hK hQ hJ hdis hTFJ hF
  -- (1) Both `i` and `j` are path starts at `t` (no incoming arrows by (2a))
  have hstart_of : ∀ x ∈ J, x ∈ activeSet K {q} J t →
      t + x ∉ interior K + (((C ∪ {q}).erase x : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) →
      isPathStart K {q} J F t x := by
    intro x hxJ hxW hex
    refine ⟨hxW, fun y hyx => ?_⟩
    obtain ⟨_, hyW, hxy, s, hsF, _, hts⟩ := hyx
    have hyC : y ∈ C := hJC (activeSet_mem_iff.mp hyW).1
    exact hex ⟨s, hF hsF, y, Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_union_left _ hyC⟩, hts.symm⟩
  have hiStart : isPathStart K {q} J F t i := hstart_of i hiJ hiW (hP.2.2.2.1 t htΩ).1
  have hjStart : isPathStart K {q} J F t j := hstart_of j hjJ hjW (hP.2.2.2.1 t htΩ).2
  -- (2) `i` cannot start a charged pair at `t` by (2b-i)
  have hiNotChg : ¬ ∃ e ∈ chargingArrows ρ, ρ.termS e = t ∧ e.2.2 = i := by
    rintro ⟨e, heC, het, hei⟩
    have heS := (Finset.mem_filter.mp heC).1
    have hsel := selected_selectable e heS
    obtain ⟨hl1, _, hterm, _, _⟩ := ρ.term_spec e heS
    obtain ⟨c, hci, hca⟩ := hsel.2.2.1
    obtain ⟨haW, hcW, hac, s', hs'F, _, hsc⟩ := hca
    have haC : e.2.1 ∈ C := hJC (activeSet_mem_iff.mp haW).1
    have hcC : c ∈ C := hJC (activeSet_mem_iff.mp hcW).1
    have hai : e.2.1 ≠ i := by rw [← hei]; exact hsel.2.1.2.2.1.symm
    have hci' : c ≠ i := hei ▸ hci
    have hs_eq : e.1 = t + (ρ.termL e : ℝ) • (e.2.1 - i) := by
      rw [het, hei] at hterm
      ext m; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hm := congrFun hterm m
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hm
      linarith
    have hin : t + (ρ.termL e : ℝ) • (e.2.1 - i) + e.2.1 - c ∈ interior K := by
      rw [← hs_eq]
      have : e.1 + e.2.1 - c = s' := sub_eq_of_eq_add hsc
      rw [this]; exact hF hs'F
    exact hP.2.2.2.2.1 t htΩ (ρ.termL e) hl1 e.2.1 haC c hcC hai hci' hac.symm hin
  -- (3) Neither `(i, true)` nor `(j, true)` is `ρ.extRole e`
  have hNotExt : ∀ e ∈ selectedArrows K q J F B X, e.1 = t →
      ¬ isTwoVertexPath K {q} J F (ρ.termS e) e.2.2 e.2.1 →
      ρ.extRole e ≠ (i, true) ∧ ρ.extRole e ≠ (j, true) := by
    intro e heS het henc
    have hex := ρ.ext_spec e heS henc
    obtain ⟨_, hsel, _, k, f, r₀, hfcyc, hfarr, he1, he2, _⟩ := Finset.mem_filter.mp heS
    have hk5 := odd_cycle_length_five hTFJ hfcyc
    have haC : e.2.1 ∈ C := hJC (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp heS).1).2).1
    -- `e.2.1` lies on cycle `f` at `t`, so it has an incoming arrow `c → e.2.1` at `t`, hence `e.2.1 ≠ i` and `c ≠ i`!
    have hpred_arr : shiftArrow K {q} J F t (f (finPred r₀)).1 e.2.1 := by
      have h := hfarr (finPred r₀)
      rw [het, finSucc_finPred_eq (by omega) r₀, ← he1] at h
      exact h
    have hpred2_arr : shiftArrow K {q} J F t (f (finPred (finPred r₀))).1 (f (finPred r₀)).1 := by
      have h := hfarr (finPred (finPred r₀))
      rw [het, finSucc_finPred_eq (by omega) (finPred r₀)] at h
      exact h
    have hai : e.2.1 ≠ i := fun h => hiStart.2 _ (h ▸ hpred_arr)
    have hci : (f (finPred r₀)).1 ≠ i := fun h => hiStart.2 _ (h ▸ hpred2_arr)
    constructor
    · intro heq
      have hex' := hex.2.2.2.2
      rw [heq] at hex'
      simp only [Bool.true_eq_false, ↓reduceIte] at hex'
      have hia : AreCompatible K i e.2.1 := compat_symm hex'.2.1
      have hca : AreCompatible K (f (finPred r₀)).1 e.2.1 := (hdg.2.2.2.2.2 t htF _ _ hpred_arr).1
      obtain ⟨_, _, _, s', hs'F, _, hts'⟩ := hpred_arr
      have hin : t + e.2.1 - (f (finPred r₀)).1 ∈ interior K := by
        rw [show t + e.2.1 - (f (finPred r₀)).1 = s' from sub_eq_of_eq_add hts']
        exact hF hs'F
      exact hP.2.2.2.2.2.1 t htΩ e.2.1 haC (f (finPred r₀)).1 (hJC (f (finPred r₀)).2) hia hca hci hin
    · intro heq
      have hex' := hex.2.2.2.2
      rw [heq] at hex'
      simp only [Bool.true_eq_false, ↓reduceIte] at hex'
      have hja : AreCompatible K j e.2.1 := compat_symm hex'.2.1
      obtain ⟨fn, hnorm, hlt⟩ := hP.2.2.2.2.2.2.2.1 t htΩ e.2.1 haC hja hai
      have hgt := hex'.2.2.2 fn ⟨i, hnorm⟩
      rw [het] at hgt
      linarith
  -- (4) Neither `(i, true)` nor `(j, true)` is suppressed at `t`
  have hNotSupp : ∀ e ∈ chargingArrows ρ, ρ.termS e = t →
      ∀ z, z ≠ e.2.1 → shiftArrow K {q} J F e.1 e.2.2 z → z ≠ i ∧ z ≠ j := by
    intro e heC het z hza hbz
    obtain ⟨heS, h2v⟩ := Finset.mem_filter.mp heC
    obtain ⟨hl1, _, hterm, _, _⟩ := ρ.term_spec e heS
    obtain ⟨_, _, _, k, f, r₀, hfcyc, hfarr, he1, he2, _⟩ := Finset.mem_filter.mp heS
    have hk5 := odd_cycle_length_five hTFJ hfcyc
    have he1F : e.1 ∈ F := (Finset.mem_product.mp (Finset.mem_filter.mp heS).1).1
    have hsupp := (ρ.supp_spec e heS h2v).2 z hza hbz
    have hs_eq : e.1 = t + (ρ.termL e : ℝ) • (e.2.1 - e.2.2) := by
      rw [het] at hterm
      ext m; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hm := congrFun hterm m
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hm
      linarith
    constructor
    · intro hzi; subst z
      let e0 := f (finPred r₀)
      let d0 := f (finPred (finPred r₀))
      have hd0_ne : d0.1 ≠ e.2.1 := by
        rw [he1]; intro heq
        have hidx : finPred (finPred r₀) = r₀ := hfcyc.2.2.1 (Subtype.ext heq)
        have h2 : finSucc (finSucc (finPred (finPred r₀))) = finSucc (finSucc r₀) := congrArg (fun x => finSucc (finSucc x)) hidx
        rw [finSucc_finPred_eq (by omega) (finPred r₀), finSucc_finPred_eq (by omega) r₀] at h2
        exact finSucc_finSucc_ne_of_ge3 (by omega) r₀ h2.symm
      have harr1 : shiftArrow K {q} J F e.1 d0.1 e0.1 := by
        have h := hfarr (finPred (finPred r₀))
        rwa [finSucc_finPred_eq (by omega) (finPred r₀)] at h
      have harr2 : shiftArrow K {q} J F e.1 e0.1 e.2.1 := by
        have h := hfarr (finPred r₀)
        rwa [finSucc_finPred_eq (by omega) r₀, ← he1] at h
      obtain ⟨_, _, _, s1, hs1F, _, hs1⟩ := harr1
      obtain ⟨_, _, _, s2, hs2F, _, hs2⟩ := harr2
      obtain ⟨_, _, _, s3, hs3F, _, hs3⟩ := hbz
      have hin1 : e.1 + e0.1 - d0.1 ∈ interior K := by
        rw [show e.1 + e0.1 - d0.1 = s1 from sub_eq_of_eq_add hs1]; exact hF hs1F
      have hin2 : e.1 + e.2.1 - e0.1 ∈ interior K := by
        rw [show e.1 + e.2.1 - e0.1 = s2 from sub_eq_of_eq_add hs2]; exact hF hs2F
      have hin3 : e.1 + i - e.2.2 ∈ interior K := by
        rw [show e.1 + i - e.2.2 = s3 from sub_eq_of_eq_add hs3]; exact hF hs3F
      have h1a : shiftArrow K {q} J F e.1 d0.1 e0.1 := by
        have h := hfarr (finPred (finPred r₀))
        rwa [finSucc_finPred_eq (by omega) (finPred r₀)] at h
      have h2a : shiftArrow K {q} J F e.1 e0.1 e.2.1 := by
        have h := hfarr (finPred r₀)
        rwa [finSucc_finPred_eq (by omega) r₀, ← he1] at h
      exact hP.2.2.2.2.2.2.1 t htΩ (ρ.termL e) hl1
        d0.1 (hJC d0.2) e0.1 (hJC e0.2) e.2.1 (hJC (he1 ▸ (f r₀).2)) e.2.2 (hJC (he2 ▸ (f (finSucc r₀)).2))
        hd0_ne (hdg.2.2.2.2.2 e.1 he1F _ _ h1a).1 (hdg.2.2.2.2.2 e.1 he1F _ _ h2a).1
        ⟨hs_eq ▸ hin1, hs_eq ▸ hin2, hs_eq ▸ hin3⟩
    · intro hzj; subst z
      have hbi : e.2.2 ≠ i := fun h => hiNotChg ⟨e, heC, het, h⟩
      have hjb : AreCompatible K j e.2.2 := compat_symm hsupp.2.1
      have hbC : e.2.2 ∈ C := hJC (he2 ▸ (f (finSucc r₀)).2)
      obtain ⟨fn, hnorm, hlt⟩ := hP.2.2.2.2.2.2.2.1 t htΩ e.2.2 hbC hjb hbi
      have hgt := hsupp.2.2.2 fn ⟨i, hnorm⟩
      rw [het] at hgt
      linarith
  -- (5) If `j` starts a charged pair `e`, `j` has 3 distinct neighbors `i`, `e.2.1`, `z`
  have hjChg_deg : ∀ e ∈ chargingArrows ρ, ρ.termS e = t → e.2.2 = j →
      e.2.1 ≠ i ∧
      ∃ z : J, z.1 ≠ i ∧ z.1 ≠ e.2.1 ∧
        (unblockedGraph K {q} J).Adj ⟨j, hjJ⟩ z ∧
        shiftArrow K {q} J F e.1 j z.1 := by
    intro e heC het hej
    obtain ⟨heS, h2v⟩ := Finset.mem_filter.mp heC
    obtain ⟨hl1, _, hterm, _, _⟩ := ρ.term_spec e heS
    obtain ⟨_, _, _, k, f, r₀, hfcyc, hfarr, he1, he2, _⟩ := Finset.mem_filter.mp heS
    have hk5 := odd_cycle_length_five hTFJ hfcyc
    have he1F : e.1 ∈ F := (Finset.mem_product.mp (Finset.mem_filter.mp heS).1).1
    have h2vt : isTwoVertexPath K {q} J F t j e.2.1 := by rw [← het, ← hej]; exact h2v
    have hai : e.2.1 ≠ i := fun h => hiStart.2 j (h ▸ h2vt.1)
    let z := f (finSucc (finSucc r₀))
    have hza : z.1 ≠ e.2.1 := by
      rw [he1]; intro heq
      exact finSucc_finSucc_ne_of_ge3 (by omega) r₀ (hfcyc.2.2.1 (Subtype.ext heq))
    have hzj_arr : shiftArrow K {q} J F e.1 j z.1 := by
      have h := hfarr (finSucc r₀)
      rwa [← he2, hej] at h
    have hadj_jz : (unblockedGraph K {q} J).Adj ⟨j, hjJ⟩ z := by
      have h := hdg.2.2.2.2.2 e.1 he1F j z.1 hzj_arr
      exact h
    have hzi : z.1 ≠ i := by
      intro hzi
      let e0 := f (finPred r₀)
      let d0 := f (finPred (finPred r₀))
      have hd0_ne : d0.1 ≠ e.2.1 := by
        rw [he1]; intro heq
        have hidx : finPred (finPred r₀) = r₀ := hfcyc.2.2.1 (Subtype.ext heq)
        have h2 : finSucc (finSucc (finPred (finPred r₀))) = finSucc (finSucc r₀) := congrArg (fun x => finSucc (finSucc x)) hidx
        rw [finSucc_finPred_eq (by omega) (finPred r₀), finSucc_finPred_eq (by omega) r₀] at h2
        exact finSucc_finSucc_ne_of_ge3 (by omega) r₀ h2.symm
      have harr1 : shiftArrow K {q} J F e.1 d0.1 e0.1 := by
        have h := hfarr (finPred (finPred r₀))
        rwa [finSucc_finPred_eq (by omega) (finPred r₀)] at h
      have harr2 : shiftArrow K {q} J F e.1 e0.1 e.2.1 := by
        have h := hfarr (finPred r₀)
        rwa [finSucc_finPred_eq (by omega) r₀, ← he1] at h
      have hs_eq : e.1 = t + (ρ.termL e : ℝ) • (e.2.1 - j) := by
        rw [het, hej] at hterm
        ext m; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hm := congrFun hterm m
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hm
        linarith
      obtain ⟨_, _, _, s1, hs1F, _, hs1⟩ := harr1
      obtain ⟨_, _, _, s2, hs2F, _, hs2⟩ := harr2
      obtain ⟨_, _, _, s3, hs3F, _, hs3⟩ := hzi ▸ hzj_arr
      have hin1 : e.1 + e0.1 - d0.1 ∈ interior K := by
        rw [show e.1 + e0.1 - d0.1 = s1 from sub_eq_of_eq_add hs1]; exact hF hs1F
      have hin2 : e.1 + e.2.1 - e0.1 ∈ interior K := by
        rw [show e.1 + e.2.1 - e0.1 = s2 from sub_eq_of_eq_add hs2]; exact hF hs2F
      have hin3 : e.1 + i - j ∈ interior K := by
        rw [show e.1 + i - j = s3 from sub_eq_of_eq_add hs3]; exact hF hs3F
      have h1a : shiftArrow K {q} J F e.1 d0.1 e0.1 := by
        have h := hfarr (finPred (finPred r₀))
        rwa [finSucc_finPred_eq (by omega) (finPred r₀)] at h
      have h2a : shiftArrow K {q} J F e.1 e0.1 e.2.1 := by
        have h := hfarr (finPred r₀)
        rwa [finSucc_finPred_eq (by omega) r₀, ← he1] at h
      exact hP.2.2.2.2.2.2.2.2 t htΩ (ρ.termL e) hl1
        d0.1 (hJC d0.2) e0.1 (hJC e0.2) e.2.1 (hJC (he1 ▸ (f r₀).2))
        hd0_ne (hdg.2.2.2.2.2 e.1 he1F _ _ h1a).1 (hdg.2.2.2.2.2 e.1 he1F _ _ h2a).1
        ⟨hs_eq ▸ hin1, hs_eq ▸ hin2, hs_eq ▸ hin3⟩
    exact ⟨hai, z, hzi, hza, hadj_jz, hzj_arr⟩
  exact ⟨hiStart, hjStart, hiNotChg, hNotExt, hNotSupp, hjChg_deg⟩

/-- Start-role budget: any set `EB` of unsuppressed start roles at `t` satisfies
`EB.card ≤ D.card + uncharged ρ t`. -/
private lemma start_roles_budget (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {J F : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hJ : (J : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqJ : q ∉ J)
    (hTF : IsTriangleFree (compatGraph K J))
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    {S : Finset ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ))}
    (hS : ∀ e ∈ S, isSelectableArrow K {q} J F e.1 e.2.1 e.2.2)
    (ρ : RolesAssignment K {q} J F S)
    {t : Fin d → ℝ} (ht : t ∈ F)
    (EB : Finset (Fin d → ℝ))
    (hEB_sub : ∀ x ∈ EB, hasRole K {q} J F t (x, true))
    (hEB_unsupp : ∀ e ∈ chargingArrows ρ, ρ.termS e = t →
      ∀ z, z ≠ e.2.1 → shiftArrow K {q} J F e.1 e.2.2 z → z ∉ EB) :
    EB.card ≤ (inactiveSet K {q} J t).card + uncharged ρ t := by
  classical
  have hQ : (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K := by simpa using hq
  have hdis : Disjoint ({q} : Finset (Fin d → ℝ)) J := by simp [hqJ]
  have hdg := lemma_midpoint_digraph hd hK hQ hJ hdis hTF hF
  let D := inactiveSet K {q} J t
  let W := activeSet K {q} J t
  let R1 : Finset (Fin d → ℝ) := D ∪ W.filter (fun x => isPathStart K {q} J F t x)
  have hdis_DW : Disjoint D (W.filter (fun x => isPathStart K {q} J F t x)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact (activeSet_mem_iff.mp (Finset.mem_filter.mp hx2).1).2 hx1
  have hR1_card : R1.card = D.card + numDirectedPaths K {q} J F t := by
    rw [Finset.card_union_of_disjoint hdis_DW]; rfl
  let Arr := (chargingArrows ρ).filter (fun e => ρ.termS e = t)
  have hex_z : ∀ e ∈ Arr, ∃ z, z ≠ e.2.1 ∧ shiftArrow K {q} J F e.1 e.2.2 z := fun e he =>
    (hS e (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2.2.2
  let SuppZ : Finset (Fin d → ℝ) := Arr.image (fun e =>
    if h : e ∈ Arr then Classical.choose (hex_z e h) else 0)
  have hSuppZ_card : SuppZ.card = received ρ t := by
    refine Finset.card_image_of_injOn fun e₁ h1 e₂ h2 heq => ?_
    have h1' : e₁ ∈ Arr := Finset.mem_coe.mp h1
    have h2' : e₂ ∈ Arr := Finset.mem_coe.mp h2
    change (if h : e₁ ∈ Arr then Classical.choose (hex_z e₁ h) else 0) =
      (if h : e₂ ∈ Arr then Classical.choose (hex_z e₂ h) else 0) at heq
    rw [dif_pos h1', dif_pos h2'] at heq
    obtain ⟨h1C, h1t⟩ := Finset.mem_filter.mp h1'
    obtain ⟨h2C, h2t⟩ := Finset.mem_filter.mp h2'
    obtain ⟨h1S, h12v⟩ := Finset.mem_filter.mp h1C
    obtain ⟨h2S, h22v⟩ := Finset.mem_filter.mp h2C
    have hz1 := Classical.choose_spec (hex_z e₁ h1')
    have hz2 := Classical.choose_spec (hex_z e₂ h2')
    exact (ρ.supp_disj_ext t ht).2 e₁ h1S e₂ h2S h1t h2t (h1t ▸ h12v) (h2t ▸ h22v)
      (Or.inr ⟨_, hz1.1, heq ▸ hz2.1, hz1.2, heq ▸ hz2.2⟩)
  have hEB_R1 : EB ⊆ R1 := by
    intro x hx
    rcases (hEB_sub x hx).2 with hD | hSt
    · exact Finset.mem_union_left _ hD
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hSt.1, hSt⟩)
  have hSuppZ_R1 : SuppZ ⊆ R1 := by
    intro z hz
    obtain ⟨e, heA, rfl⟩ := Finset.mem_image.mp hz
    simp only [dif_pos heA]
    obtain ⟨heC, het⟩ := Finset.mem_filter.mp heA
    obtain ⟨heS, h2v⟩ := Finset.mem_filter.mp heC
    have hsp := Classical.choose_spec (hex_z e heA)
    have hr := ((ρ.supp_spec e heS h2v).2 _ hsp.1 hsp.2).1
    rw [het] at hr
    rcases hr.2 with hD | hSt
    · exact Finset.mem_union_left _ hD
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hSt.1, hSt⟩)
  have hdisj : Disjoint EB SuppZ := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    obtain ⟨e, heA, hzeq⟩ := Finset.mem_image.mp hz2
    simp only [dif_pos heA] at hzeq
    obtain ⟨heC, het⟩ := Finset.mem_filter.mp heA
    have hsp := Classical.choose_spec (hex_z e heA)
    exact hEB_unsupp e heC het z (hzeq ▸ hsp.1) (hzeq ▸ hsp.2) hz1
  have hle := Finset.card_le_card (Finset.union_subset hEB_R1 hSuppZ_R1)
  rw [Finset.card_union_of_disjoint hdisj, hSuppZ_card, hR1_card] at hle
  have hrec := received_le_paths ρ (hdg.2.2.2.2.1 t ht)
  unfold uncharged
  change EB.card ≤ D.card + (numDirectedPaths K {q} J F t - received ρ t)
  omega

/-- On any even-length path of a functional digraph, any involution `mate` along `arr`-edges
with no fixed points on the path pairs `(v_{2k}, v_{2k+1})`. -/
private lemma fd_even_path_mate {α : Type*} [DecidableEq α]
    {W : Finset α} {arr : α → α → Prop} (hfd : FuncDigraph W arr)
    {mate : α → α} (hinv : Function.Involutive mate)
    (hadj : ∀ x, mate x ≠ x → arr x (mate x) ∨ arr (mate x) x)
    {s : α} (hsW : s ∈ W) (hst : ∀ u, ¬ arr u s)
    (heven : Even (fdPathLen hfd s))
    (hnofix : ∀ k < fdPathLen hfd s, mate (fdPathAt hfd s k) ≠ fdPathAt hfd s k) :
    ∀ k, 2 * k + 1 < fdPathLen hfd s →
      mate (fdPathAt hfd s (2 * k)) = fdPathAt hfd s (2 * k + 1) ∧
      mate (fdPathAt hfd s (2 * k + 1)) = fdPathAt hfd s (2 * k) := by
  intro k
  induction k with
  | zero =>
    intro hlt
    have h0 : fdPathAt hfd s 0 = s := fdPathAt_zero hfd hsW hst
    have hne := hnofix 0 (by omega)
    have h01 : arr (fdPathAt hfd s 0) (fdPathAt hfd s 1) := fdPathAt_adj hfd hsW hst hlt
    have hm0 : mate (fdPathAt hfd s 0) = fdPathAt hfd s 1 := by
      rcases hadj _ hne with h1 | h2
      · exact hfd.unique_out _ _ _ h1 h01
      · exfalso; rw [h0] at h2; exact hst _ h2
    exact ⟨hm0, by rw [← hm0, hinv]⟩
  | succ k ih =>
    intro hlt
    have hprev := ih (by omega)
    have hne := hnofix (2 * (k + 1)) (by omega)
    have hfwd : arr (fdPathAt hfd s (2 * (k + 1))) (fdPathAt hfd s (2 * (k + 1) + 1)) :=
      fdPathAt_adj hfd hsW hst hlt
    have hbwd : arr (fdPathAt hfd s (2 * k + 1)) (fdPathAt hfd s (2 * (k + 1))) :=
      fdPathAt_adj hfd hsW hst (by omega)
    have hm : mate (fdPathAt hfd s (2 * (k + 1))) = fdPathAt hfd s (2 * (k + 1) + 1) := by
      rcases hadj _ hne with h1 | h2
      · exact hfd.unique_out _ _ _ h1 hfwd
      · exfalso
        have heq := hfd.unique_in _ _ _ h2 hbwd
        have hm2 := congrArg mate heq
        rw [hinv, hprev.2] at hm2
        have hdisj := (fdPathAt_disjoint hfd hsW hst hsW hst (by omega) (by omega) hm2).2
        omega
    exact ⟨hm, by rw [← hm, hinv]⟩

set_option maxHeartbeats 1600000 in
/-- **Two-uncharged-start exclusion** (TeX L1437–1460):
for any edge `ij ∈ E(H[J])` and patch `Ω` with `PatchExclusionsHold K {q} C i j Ω`,
at any active input `t ∈ F ∩ Ω` where `j` does not start a charged pair, `1 ≤ gain ρ t`. -/
private lemma two_uncharged_start_exclusion (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {C J F : Finset (Fin d → ℝ)} {q i j : Fin d → ℝ} {Ω : Set (Fin d → ℝ)}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqC : q ∉ C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hJC : J ⊆ C) (hEven : Even J.card)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    {useLJ : Bool} {B X : Finset J}
    (hs : IsSparseBarrier K q J useLJ B X)
    (hiJ : i ∈ J) (hjJ : j ∈ J)
    (hij : (unblockedGraph K {q} J).Adj ⟨i, hiJ⟩ ⟨j, hjJ⟩)
    (hP : PatchExclusionsHold K {q} C i j Ω)
    (ρ : RolesAssignment K {q} J F (selectedArrows K q J F B X))
    {t : Fin d → ℝ} (htF : t ∈ F) (htΩ : t ∈ Ω)
    (hiW : i ∈ activeSet K {q} J t) (hjW : j ∈ activeSet K {q} J t)
    (hjUnch : ¬ ∃ e ∈ chargingArrows ρ, ρ.termS e = t ∧ e.2.2 = j) :
    1 ≤ gain ρ t := by
  classical
  have hJ : (J : Set (Fin d → ℝ)) ⊆ frontier K := fun _ hx => hC (hJC hx)
  have hqJ : q ∉ J := fun h => hqC (hJC h)
  have hQ : (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K := by simpa using hq
  have hdis : Disjoint ({q} : Finset (Fin d → ℝ)) J := by simp [hqJ]
  have hTFJ : IsTriangleFree (compatGraph K J) := triangle_free_subset hJC hTF
  have hdg := lemma_midpoint_digraph hd hK hQ hJ hdis hTFJ hF
  obtain ⟨hiStart, hjStart, hiUnch, hNotExt, hNotSupp, _⟩ :=
    patch_exclusions_roles hd hK hC hq hqC hTF hJC hF hiJ hjJ hij hP ρ htF htΩ hiW hjW
  have hij_ne : i ≠ j := fun h =>
    (unblockedGraph K {q} J).loopless.irrefl ⟨i, hiJ⟩ ((Subtype.ext h : (⟨i, hiJ⟩ : J) = ⟨j, hjJ⟩) ▸ hij)
  by_contra hlt
  have hg0 : gain ρ t = 0 := by omega
  let W := activeSet K {q} J t
  let D := inactiveSet K {q} J t
  let St := (selectedArrows K q J F B X).filter (fun e => e.1 = t)
  have hWJ : W ⊆ J := fun x hx => (activeSet_mem_iff.mp hx).1
  have hfd : FuncDigraph W (shiftArrow K {q} J F t) :=
    ⟨fun _ _ h => h.2.1, fun _ _ h => h.1, fun _ h => h.2.2.1 rfl,
     hdg.2.2.2.1 t htF, hdg.2.2.2.2.1 t htF⟩
  let Starts := fdStarts W (shiftArrow K {q} J F t)
  let OddStarts := Starts.filter (fun s => Odd (fdPathLen hfd s))
  let ChgStarts := Starts.filter (fun s => ∃ e ∈ chargingArrows ρ, ρ.termS e = t ∧ e.2.2 = s)
  have hStarts_card : Starts.card = numDirectedPaths K {q} J F t := by
    unfold numDirectedPaths; congr 1; ext x; constructor
    · intro h; have hm := Finset.mem_filter.mp h; exact Finset.mem_filter.mpr ⟨hm.1, hm.1, hm.2⟩
    · intro h; have hm := Finset.mem_filter.mp h; exact Finset.mem_filter.mpr ⟨hm.1, hm.2.2⟩
  have hChg_card : ChgStarts.card = received ρ t := by
    symm; refine Finset.card_bij (fun e _ => e.2.2) ?_ ?_ ?_
    · intro e he
      obtain ⟨heC, het⟩ := Finset.mem_filter.mp he
      have h2vt : isTwoVertexPath K {q} J F t e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h2vt.1.2.1, h2vt.2.1⟩, e, heC, het, rfl⟩
    · intro e₁ h1 e₂ h2 hbeq
      obtain ⟨h1C, h1t⟩ := Finset.mem_filter.mp h1; obtain ⟨h2C, h2t⟩ := Finset.mem_filter.mp h2
      obtain ⟨h1S, h12v⟩ := Finset.mem_filter.mp h1C; obtain ⟨h2S, h22v⟩ := Finset.mem_filter.mp h2C
      have haeq := hdg.2.2.2.2.1 t htF e₁.2.2 _ _ (h1t ▸ h12v).1 (hbeq ▸ (h2t ▸ h22v).1)
      exact ρ.charge_inj e₁ h1S e₂ h2S h12v h22v (h1t.trans h2t.symm) hbeq haeq
    · intro s hs; obtain ⟨_, e, heC, het, rfl⟩ := Finset.mem_filter.mp hs
      exact ⟨e, Finset.mem_filter.mpr ⟨heC, het⟩, rfl⟩
  have hChg_len2 : ∀ s ∈ ChgStarts, fdPathLen hfd s = 2 := by
    intro s hs; obtain ⟨hsS, e, heC, het, rfl⟩ := Finset.mem_filter.mp hs
    have h2vt : isTwoVertexPath K {q} J F t e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
    have ⟨hsW, hst⟩ := Finset.mem_filter.mp hsS
    have h1 : fdWalk (shiftArrow K {q} J F t) e.2.2 1 = some e.2.1 := by
      simp [fdWalk, (fdNext_eq_some hfd).mpr h2vt.1]
    have h2 : fdWalk (shiftArrow K {q} J F t) e.2.2 2 = none := by
      change (fdWalk (shiftArrow K {q} J F t) e.2.2 1).bind (fdNext (shiftArrow K {q} J F t)) = none
      rw [h1, Option.bind_some]; unfold fdNext; rw [dif_neg (by push_neg; exact h2vt.2.2)]
    unfold fdPathLen; rw [dif_pos ⟨hsW, hst⟩]
    apply le_antisymm (Nat.find_min' (fdWalk_terminates hfd hsW hst) h2)
    by_contra hlt'; push_neg at hlt'
    have h0' := fdWalk_none_mono (show Nat.find (fdWalk_terminates hfd hsW hst) ≤ 1 by omega)
      (Nat.find_spec (fdWalk_terminates hfd hsW hst))
    rw [h0'] at h1; exact absurd h1 (by simp)
  have hOdd_disj_Chg : Disjoint OddStarts ChgStarts := by
    rw [Finset.disjoint_left]; intro s h1 h2
    have hodd := (Finset.mem_filter.mp h1).2; rw [hChg_len2 s h2] at hodd
    exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ hodd
  have hiS : i ∈ Starts := Finset.mem_filter.mpr ⟨hiW, hiStart.2⟩
  have hjS : j ∈ Starts := Finset.mem_filter.mpr ⟨hjW, hjStart.2⟩
  have hiNC : i ∉ ChgStarts := fun h => hiUnch (Finset.mem_filter.mp h).2
  have hjNC : j ∉ ChgStarts := fun h => hjUnch (Finset.mem_filter.mp h).2
  -- `2 ≤ uncharged ρ t`, so `gain = 0` forces `D.card = 2`, `uncharged = 2`, `sent = 0`,
  -- and `Starts \ ChgStarts = {i, j}`!
  have h2_le_unch : 2 ≤ uncharged ρ t := by
    have hsub : {i, j} ⊆ Starts \ ChgStarts :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hiS, hiNC⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hjS, hjNC⟩)⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hij_ne, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      hStarts_card, hChg_card] at hc
    exact hc
  have hD_le2 : D.card ≤ 2 := inactive_le_two hTFJ q t
  have hbal : D.card ≤ uncharged ρ t + sent ρ t := sparse_pointwise_balance hd hK hJ hq hqJ hTFJ hEven hF hs ρ t htF
  unfold gain at hg0
  change uncharged ρ t + sent ρ t - D.card = 0 at hg0
  have hD2 : D.card = 2 := by omega
  have hunch2 : uncharged ρ t = 2 := by omega
  have hsent0 : sent ρ t = 0 := by omega
  have hUnchStarts_eq : Starts \ ChgStarts = {i, j} := by
    refine (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hiS, hiNC⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hjS, hjNC⟩)⟩) ?_).symm
    rw [Finset.card_pair hij_ne, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
      hStarts_card, hChg_card]
    exact hunch2.le
  have hOdd_sub_ij : OddStarts ⊆ {i, j} := by
    intro s hsO
    have hsS := (Finset.mem_filter.mp hsO).1
    have hsNC : s ∉ ChgStarts := fun h => Finset.disjoint_left.mp hOdd_disj_Chg hsO h
    exact hUnchStarts_eq ▸ Finset.mem_sdiff.mpr ⟨hsS, hsNC⟩
  -- ExtraBlocked `{(i, true), (j, true)}` has card 2 → `St.card ≤ 6`!
  let EB2 : Finset (Role d) := {(i, true), (j, true)}
  have hEB2_card : EB2.card = 2 := Finset.card_pair (by simp [hij_ne])
  have hEB2_sub : EB2 ⊆ (J ×ˢ ({false, true} : Finset Bool)).filter (fun r => hasRole K {q} J F t r) := by
    intro r hr; rcases Finset.mem_insert.mp hr with rfl | h2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hiJ, by simp⟩, hiJ, Or.inr hiStart⟩
    · rw [Finset.mem_singleton.mp h2]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hjJ, by simp⟩, hjJ, Or.inr hjStart⟩
  have hEB2_notExt : ∀ e ∈ selectedArrows K q J F B X, e.1 = t →
      ¬ isTwoVertexPath K {q} J F (ρ.termS e) e.2.2 e.2.1 → ρ.extRole e ∉ EB2 := by
    intro e heS het henc hr
    have ⟨h1, h2⟩ := hNotExt e heS het henc
    rcases Finset.mem_insert.mp hr with h | h
    · exact h1 h
    · exact h2 (Finset.mem_singleton.mp h)
  have hEB2_notSupp : ∀ e ∈ chargingArrows ρ, ρ.termS e = t →
      (∀ x, x ≠ e.2.2 → shiftArrow K {q} J F e.1 x e.2.1 → (x, false) ∉ EB2) ∧
      (∀ z, z ≠ e.2.1 → shiftArrow K {q} J F e.1 e.2.2 z → (z, true) ∉ EB2) := by
    intro e heC het
    refine ⟨fun x _ _ h => by simp [EB2] at h, fun z hza hbz h => ?_⟩
    have ⟨h1, h2⟩ := hNotSupp e heC het z hza hbz
    rcases Finset.mem_insert.mp h with h' | h'
    · exact h1 (congrArg Prod.fst h')
    · exact h2 (congrArg Prod.fst (Finset.mem_singleton.mp h'))
  have hSt_le6 : St.card ≤ 6 := by
    have hb := sparse_role_budget hd hK hJ hq hqJ hTFJ hF
      (fun e he => selected_selectable e he) ρ htF ∅ EB2
      (Finset.empty_subset _) hEB2_sub
      (fun _ _ _ _ => Finset.notMem_empty _) hEB2_notExt
      (Finset.disjoint_empty_right _) hEB2_notSupp 0 (by simp)
    change St.card + EB2.card + 0 ≤ sent ρ t + 2 * (D.card + uncharged ρ t) at hb
    omega
  -- Setup sparse barrier `SD` for the supported pair `D = {u, v}`
  have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, v, huv, hDuv⟩ := Finset.card_eq_two.mp hD2
  have huD : u ∈ D := hDuv ▸ Finset.mem_insert_self u {v}
  have hvD : v ∈ D := hDuv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have huJ : u ∈ J := (inactive_light huD).1
  have hvJ : v ∈ J := (inactive_light hvD).1
  have hsup : IsSupportedPair K q u v := inactive_supported_pair hq (hF htF) huD hvD huv
  obtain ⟨XD, hXDX, hSD_bound⟩ := hs.2.1 ⟨u, huJ⟩ ⟨v, hvJ⟩ hsup
  let uJ : J := ⟨u, huJ⟩; let vJ : J := ⟨v, hvJ⟩
  let SD : Finset J := B ∪ {uJ, vJ} ∪ XD
  let DJ : Finset J := {uJ, vJ}
  have hDJ_card : DJ.card = 2 := Finset.card_pair (fun h => huv (congrArg Subtype.val h))
  have hDJ_sub : DJ ⊆ SD := fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hDSD_mem : ∀ x : J, x.1 ∈ D ↔ x ∈ DJ := fun x => by
    simp only [DJ, hDuv, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.imp Subtype.ext Subtype.ext, fun h => h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
  let J0 := if useLJ then supportedUnblockedGraph K q J else unblockedGraph K {q} J
  have hH_to_J0 : ∀ x y : J, (unblockedGraph K {q} J).Adj x y → J0.Adj x y := fun x y hxy => by
    cases useLJ
    · exact hxy
    · exact Or.inl ⟨hxy.1, hxy.2 q (Finset.mem_singleton_self q)⟩
  have hSD_le_odd : SD.card ≤ oddComponentsCount (J0.induce {w : J | w ∉ SD}) := by
    dsimp only at hSD_bound; convert hSD_bound using 1
    · congr 1; ext x; simp [SD, uJ, vJ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    · exact oddComponentsCount_induce_congr (by ext x; simp [SD, uJ, vJ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton])
  let pickSD : Finset (Fin d → ℝ) → Fin d → ℝ := fun O =>
    if h1 : ∃ x ∈ O, ∃ hx : x ∈ J, (⟨x, hx⟩ : J) ∈ SD then Classical.choose h1
    else if h2 : O.Nonempty then Classical.choose h2 else 0
  have hpickSD : ∀ O : Finset (Fin d → ℝ), O.Nonempty → pickSD O ∈ O := fun O hO => by
    unfold pickSD
    by_cases h1 : ∃ x ∈ O, ∃ hx : x ∈ J, (⟨x, hx⟩ : J) ∈ SD
    · rw [dif_pos h1]; exact (Classical.choose_spec h1).1
    · rw [dif_neg h1, dif_pos hO]; exact Classical.choose_spec hO
  -- Helper: lift `fd_involution_matching` to `J`
  have hmatch_for : ∀ (fl : (Fin d → ℝ) → Bool),
      ∃ (OddCyc : Finset (Finset (Fin d → ℝ))) (mateJ : J → J),
        (∀ O ∈ OddCyc, O ⊆ W ∧ Odd O.card ∧ 3 ≤ O.card ∧
          ∃ (f : Fin O.card → Fin d → ℝ), Function.Injective f ∧
            (∀ r, f r ∈ O) ∧ (∀ r, shiftArrow K {q} J F t (f r) (f (finSucc r)))) ∧
        (∀ O₁ ∈ OddCyc, ∀ O₂ ∈ OddCyc, O₁ ≠ O₂ → Disjoint O₁ O₂) ∧
        (∀ (k : ℕ) (f : Fin k → Fin d → ℝ), Odd k → 3 ≤ k → Function.Injective f →
          (∀ r, shiftArrow K {q} J F t (f r) (f (finSucc r))) →
          ∃ O ∈ OddCyc, ∀ r, f r ∈ O) ∧
        Function.Involutive mateJ ∧
        (∀ x ∈ DJ, mateJ x = x) ∧
        (∀ x, mateJ x ≠ x → J0.Adj x (mateJ x)) ∧
        (∀ x, mateJ x ≠ x → shiftArrow K {q} J F t x.1 (mateJ x).1 ∨ shiftArrow K {q} J F t (mateJ x).1 x.1) ∧
        (∀ s ∈ Starts, fdPathLen hfd s = 2 →
          ∀ (hsJ : s ∈ J) (heJ : fdPathEnd hfd s ∈ J),
            mateJ ⟨s, hsJ⟩ = ⟨fdPathEnd hfd s, heJ⟩ ∧ mateJ ⟨fdPathEnd hfd s, heJ⟩ = ⟨s, hsJ⟩) ∧
        (∀ x : J, x ∉ DJ → (mateJ x = x ↔
          (∃ s ∈ OddStarts, x.1 = if fl s then fdPathEnd hfd s else s) ∨
          (∃ O ∈ OddCyc, x.1 = pickSD O))) := by
    intro fl
    obtain ⟨OddCyc, mate, hOC, hOCdisj, _, hOCall, hinv, hfixOut, hadjM, h2match, hfixW⟩ :=
      fd_involution_matching hfd fl pickSD hpickSD
    have hmateJ_mem : ∀ x : J, mate x.1 ∈ J := fun x => by
      by_cases hxW : x.1 ∈ W
      · by_cases hfx : mate x.1 = x.1
        · rw [hfx]; exact x.2
        · rcases hadjM x.1 hfx with h1 | h2
          · exact hWJ (hfd.mem_right _ _ h1)
          · exact hWJ (hfd.mem_left _ _ h2)
      · rw [hfixOut x.1 hxW]; exact x.2
    let mateJ : J → J := fun x => ⟨mate x.1, hmateJ_mem x⟩
    refine ⟨OddCyc, mateJ, hOC, hOCdisj, hOCall, fun x => Subtype.ext (hinv x.1), ?_, ?_, ?_, ?_, ?_⟩
    · intro x hxD; exact Subtype.ext (hfixOut x.1 fun h => (activeSet_mem_iff.mp h).2 ((hDSD_mem x).mpr hxD))
    · intro x hne
      have hne1 : mate x.1 ≠ x.1 := fun h => hne (Subtype.ext h)
      rcases hadjM x.1 hne1 with h1 | h2
      · exact hH_to_J0 _ _ (hdg.2.2.2.2.2 t htF x.1 (mate x.1) h1)
      · exact hH_to_J0 _ _ (SimpleGraph.Adj.symm (G := unblockedGraph K {q} J) (hdg.2.2.2.2.2 t htF (mate x.1) x.1 h2))
    · intro x hne; exact hadjM x.1 (fun h => hne (Subtype.ext h))
    · intro s hs hlen hsJ heJ
      have ⟨h1, h2⟩ := h2match s hs hlen; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
    · intro x hxND
      have hxW : x.1 ∈ W := activeSet_mem_iff.mpr ⟨x.2, fun h => hxND ((hDSD_mem x).mp h)⟩
      constructor
      · intro hfx
        rcases (hfixW x.1 hxW).mp (congrArg Subtype.val hfx) with ⟨s, hs, hodd, heq⟩ | ⟨O, hO, heq⟩
        · exact Or.inl ⟨s, Finset.mem_filter.mpr ⟨hs, hodd⟩, heq⟩
        · exact Or.inr ⟨O, hO, heq⟩
      · rintro (⟨s, hs, heq⟩ | ⟨O, hO, heq⟩)
        · exact Subtype.ext ((hfixW x.1 hxW).mpr (Or.inl ⟨s, (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2, heq⟩))
        · exact Subtype.ext ((hfixW x.1 hxW).mpr (Or.inr ⟨O, hO, heq⟩))
  obtain ⟨OddCyc, mateL, hOC, hOCdisj, hOCall, hinvL, hDfixL, hadjL, harrL, h2mL, hfixL⟩ :=
    hmatch_for (fun _ => false)
  let M0Set := OddCyc.filter (fun O => ∀ x ∈ O, ∀ hx : x ∈ J, (⟨x, hx⟩ : J) ∉ SD)
  let M1Set := OddCyc.filter (fun O => ∃ x ∈ O, ∃ hx : x ∈ J, (⟨x, hx⟩ : J) ∈ SD)
  -- `M0Set.card ≤ 1` (since `M0Set.card ≥ 2` gives `10 ≤ St.card`, contradicting `St.card ≤ 6`!)
  have hM0_le1 : M0Set.card ≤ 1 := by
    by_contra hgt
    obtain ⟨O₁, hO1, O₂, hO2, hO12⟩ := Finset.one_lt_card.mp (by omega : 1 < M0Set.card)
    have hO1A := (Finset.mem_filter.mp hO1).1; have hO2A := (Finset.mem_filter.mp hO2).1
    obtain ⟨h1W, h1odd, h1ge3, f₁, h1inj, h1O, h1arr⟩ := hOC O₁ hO1A
    obtain ⟨h2W, h2odd, h2ge3, f₂, h2inj, h2O, h2arr⟩ := hOC O₂ hO2A
    have h5_1 := (oddCyc_selected_card hs htF hDne (hdg.2.2.2.2.2 t htF)
      (h1W.trans hWJ) h1odd h1ge3 h1inj h1O h1arr).2
      (fun r hB => (Finset.mem_filter.mp hO1).2 (f₁ r) (h1O r) _ (Finset.mem_union_left _ (Finset.mem_union_left _ hB)))
    have h5_2 := (oddCyc_selected_card hs htF hDne (hdg.2.2.2.2.2 t htF)
      (h2W.trans hWJ) h2odd h2ge3 h2inj h2O h2arr).2
      (fun r hB => (Finset.mem_filter.mp hO2).2 (f₂ r) (h2O r) _ (Finset.mem_union_left _ (Finset.mem_union_left _ hB)))
    have hdisj_St : Disjoint (St.filter (fun e => e.2.1 ∈ O₁ ∧ e.2.2 ∈ O₁))
        (St.filter (fun e => e.2.1 ∈ O₂ ∧ e.2.2 ∈ O₂)) := by
      rw [Finset.disjoint_left]; intro e he1 he2
      exact Finset.disjoint_left.mp (hOCdisj O₁ hO1A O₂ hO2A hO12)
        (Finset.mem_filter.mp he1).2.1 (Finset.mem_filter.mp he2).2.1
    have hcard_u := Finset.card_le_card (Finset.union_subset
      (Finset.filter_subset (fun e => e.2.1 ∈ O₁ ∧ e.2.2 ∈ O₁) St)
      (Finset.filter_subset (fun e => e.2.1 ∈ O₂ ∧ e.2.2 ∈ O₂) St))
    rw [Finset.card_union_of_disjoint hdisj_St] at hcard_u
    have h5_1' : 5 ≤ (St.filter (fun e => e.2.1 ∈ O₁ ∧ e.2.2 ∈ O₁)).card := h5_1
    have h5_2' : 5 ≤ (St.filter (fun e => e.2.1 ∈ O₂ ∧ e.2.2 ∈ O₂)).card := h5_2
    omega
  -- Helper: any involution `m` on `J` fixing `DJ`, along `J0`-edges, whose fixed points outside `DJ`
  -- lie in `{pickSD O | O ∈ OddCyc}`, contradicts `M0Set.card ≤ 1`!
  have hno_zero_path_mate : ∀ (m : J → J),
      Function.Involutive m → (∀ x ∈ DJ, m x = x) → (∀ x, m x ≠ x → J0.Adj x (m x)) →
      (∀ x : J, x ∉ DJ → (m x = x ↔ ∃ O ∈ OddCyc, x.1 = pickSD O)) → False := by
    intro m hinvM hDfixM hadjM hfixM
    have hbar := involution_matching_barrier J0 SD DJ hDJ_sub m hinvM hDfixM hadjM
    let ExpOutM := Finset.univ.filter (fun x : J => x ∉ SD ∧ m x = x)
    let ExpSDM := SD.filter (fun x : J => x ∉ DJ ∧ m x = x)
    have hExpOut_le : ExpOutM.card ≤ M0Set.card := by
      refine Finset.card_le_card_of_injOn
        (fun x => if h : ∃ O ∈ M0Set, x.1 = pickSD O then Classical.choose h else ∅) ?_ ?_
      · intro x hx
        obtain ⟨_, hxNSD, hfx⟩ := Finset.mem_filter.mp hx
        obtain ⟨O, hO, hxo⟩ := (hfixM x (fun h => hxNSD (hDJ_sub h))).mp hfx
        have hOM0 : O ∈ M0Set := by
          refine Finset.mem_filter.mpr ⟨hO, ?_⟩
          by_contra hmeet; push_neg at hmeet
          have hpk : (⟨pickSD O, hWJ ((hOC O hO).1 (hpickSD O (Finset.card_pos.mp (by have := (hOC O hO).2.2.1; omega))))⟩ : J) ∈ SD := by
            simp only [pickSD, dif_pos hmeet]; exact (Classical.choose_spec hmeet).2.choose_spec
          exact hxNSD (by convert hpk using 1; exact Subtype.ext hxo)
        have hex : ∃ O ∈ M0Set, x.1 = pickSD O := ⟨O, hOM0, hxo⟩
        simp only [dif_pos hex]; exact (Classical.choose_spec hex).1
      · intro x₁ h1 x₂ h2 heq
        have hex : ∀ x ∈ ExpOutM, ∃ O ∈ M0Set, x.1 = pickSD O := fun x hx => by
          obtain ⟨_, hxNSD, hfx⟩ := Finset.mem_filter.mp hx
          obtain ⟨O, hO, hxo⟩ := (hfixM x (fun h => hxNSD (hDJ_sub h))).mp hfx
          refine ⟨O, Finset.mem_filter.mpr ⟨hO, ?_⟩, hxo⟩
          by_contra hmeet; push_neg at hmeet
          have hpk : (⟨pickSD O, hWJ ((hOC O hO).1 (hpickSD O (Finset.card_pos.mp (by have := (hOC O hO).2.2.1; omega))))⟩ : J) ∈ SD := by
            simp only [pickSD, dif_pos hmeet]; exact (Classical.choose_spec hmeet).2.choose_spec
          exact hxNSD (by convert hpk using 1; exact Subtype.ext hxo)
        have he1 := hex x₁ h1; have he2 := hex x₂ h2
        simp only [dif_pos he1, dif_pos he2] at heq
        exact Subtype.ext ((Classical.choose_spec he1).2.trans
          ((congrArg pickSD heq).trans (Classical.choose_spec he2).2.symm))
    have hSD_ge2 : 2 ≤ SD.card := hDJ_card ▸ Finset.card_le_card hDJ_sub
    have h1 : oddComponentsCount (J0.induce {w : J | w ∉ SD}) + ExpSDM.card ≤
        ExpOutM.card + (SD.card - DJ.card) := hbar.1
    rw [hDJ_card] at h1
    omega
  -- Helper for the mixed-parity cases (one odd `sO`, one even `sE`):
  have hone_odd_even : ∀ (sO sE : Fin d → ℝ) (hsOJ : sO ∈ J) (hsEJ : sE ∈ J),
      (unblockedGraph K {q} J).Adj ⟨sO, hsOJ⟩ ⟨sE, hsEJ⟩ →
      sO ∈ Starts → sE ∈ Starts → sE ∉ ChgStarts → sO ≠ sE →
      Odd (fdPathLen hfd sO) → Even (fdPathLen hfd sE) →
      OddStarts = {sO} → False := by
      intro sO sE hsOJ hsEJ hOE hsOS hsES hsE_NC hOEn hsOodd hsEeven hOddEq
      have hsOW : sO ∈ W := (Finset.mem_filter.mp hsOS).1
      have hsOst : ∀ u, ¬ shiftArrow K {q} J F t u sO := (Finset.mem_filter.mp hsOS).2
      have hsEW : sE ∈ W := (Finset.mem_filter.mp hsES).1
      have hsEst : ∀ u, ¬ shiftArrow K {q} J F t u sE := (Finset.mem_filter.mp hsES).2
      set eO := fdPathEnd hfd sO
      set eE := fdPathEnd hfd sE
      have heOW : eO ∈ W := fdWalk_mem hfd hsOW _ _ (fdPathAt_spec hfd hsOW hsOst (by have := fdPathLen_pos hfd hsOW hsOst; omega))
      have heEW : eE ∈ W := fdWalk_mem hfd hsEW _ _ (fdPathAt_spec hfd hsEW hsEst (by have := fdPathLen_pos hfd hsEW hsEst; omega))
      have heOJ : eO ∈ J := hWJ heOW; have heEJ : eE ∈ J := hWJ heEW
      have heOND : (⟨eO, heOJ⟩ : J) ∉ DJ := fun h => (activeSet_mem_iff.mp heOW).2 ((hDSD_mem _).mpr h)
      have heEND : (⟨eE, heEJ⟩ : J) ∉ DJ := fun h => (activeSet_mem_iff.mp heEW).2 ((hDSD_mem _).mpr h)
      -- First matching `mate1` exposing `eO` (`fl = fun _ => true`)
      obtain ⟨OddCyc1, mate1, hOC1, hOC1disj, hOC1all, hinv1, hDfix1, hadj1, _, h2m1, hfix1⟩ :=
        hmatch_for (fun _ => true)
      -- Show `OddCyc1 = OddCyc` (same functional digraph!)
      have hOC1_eq : OddCyc1 = OddCyc := by
        have hsub : ∀ (A B : Finset (Finset (Fin d → ℝ))),
            (∀ O ∈ A, O ⊆ W ∧ Odd O.card ∧ 3 ≤ O.card ∧
              ∃ (f : Fin O.card → Fin d → ℝ), Function.Injective f ∧
                (∀ r, f r ∈ O) ∧ (∀ r, shiftArrow K {q} J F t (f r) (f (finSucc r)))) →
            (∀ O ∈ B, O ⊆ W ∧ Odd O.card ∧ 3 ≤ O.card ∧
              ∃ (f : Fin O.card → Fin d → ℝ), Function.Injective f ∧
                (∀ r, f r ∈ O) ∧ (∀ r, shiftArrow K {q} J F t (f r) (f (finSucc r)))) →
            (∀ (k : ℕ) (f : Fin k → Fin d → ℝ), Odd k → 3 ≤ k → Function.Injective f →
              (∀ r, shiftArrow K {q} J F t (f r) (f (finSucc r))) → ∃ O ∈ B, ∀ r, f r ∈ O) →
            A ⊆ B := by
          intro A B hA hB hBall O hOA
          obtain ⟨_, hOodd, hOge3, f, hfinj, hfO, hfarr⟩ := hA O hOA
          obtain ⟨O', hO'B, hO'mem⟩ := hBall O.card f hOodd hOge3 hfinj hfarr
          obtain ⟨_, _, h'ge3, f', hf'inj, hf'O, hf'arr⟩ := hB O' hO'B
          have himg : Finset.univ.image f = O := Finset.eq_of_subset_of_card_le
            (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfO r)
            (by rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin])
          have hsub1 : O ⊆ O' := fun x hx => by
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hx); exact hO'mem r
          have himg' : Finset.univ.image f' = O' := Finset.eq_of_subset_of_card_le
            (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hf'O r)
            (by rw [Finset.card_image_of_injective _ hf'inj, Finset.card_univ, Fintype.card_fin])
          obtain ⟨r0, _, hr0⟩ := Finset.mem_image.mp (himg'.symm ▸ hsub1 (hfO ⟨0, by omega⟩))
          have hstepO : ∀ x ∈ O, ∀ y, shiftArrow K {q} J F t x y → y ∈ O := by
            intro x hx y hxy
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hx)
            rw [hdg.2.2.2.2.1 t htF (f r) y _ hxy (hfarr r)]; exact hfO _
          have hall : ∀ n : ℕ, f' ⟨(r0.1 + n) % O'.card, Nat.mod_lt _ (by omega)⟩ ∈ O := by
            intro n; induction n with
            | zero => simpa [Nat.mod_eq_of_lt r0.2, hr0] using hfO ⟨0, by omega⟩
            | succ n ih =>
              have hs_eq : finSucc (⟨(r0.1 + n) % O'.card, Nat.mod_lt _ (by omega)⟩ : Fin O'.card) =
                  ⟨(r0.1 + (n + 1)) % O'.card, Nat.mod_lt _ (by omega)⟩ := by ext; simp [finSucc, Nat.add_assoc]
              exact hstepO _ ih _ (hs_eq ▸ hf'arr _)
          have hsub2 : O' ⊆ O := fun x hx => by
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (himg'.symm ▸ hx)
            have hmod : (r0.1 + (r.1 + O'.card - r0.1)) % O'.card = r.1 := by
              have : r0.1 + (r.1 + O'.card - r0.1) = O'.card + r.1 := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt r.2]
            convert hall (r.1 + O'.card - r0.1) using 2; ext; exact hmod.symm
          exact (Finset.Subset.antisymm hsub1 hsub2) ▸ hO'B
        exact Finset.Subset.antisymm (hsub OddCyc1 OddCyc hOC1 hOC hOCall) (hsub OddCyc OddCyc1 hOC hOC1 hOC1all)
      have hbar1 := involution_matching_barrier J0 SD DJ hDJ_sub mate1 hinv1 hDfix1 hadj1
      let ExpOut1 := Finset.univ.filter (fun x : J => x ∉ SD ∧ mate1 x = x)
      let ExpSD1 := SD.filter (fun x : J => x ∉ DJ ∧ mate1 x = x)
      have hExpOut1_le : ExpOut1.card ≤ 1 + M0Set.card := by
        let E1 := ExpOut1.filter (fun x : J => x.1 = eO)
        let E2 := ExpOut1.filter (fun x : J => ∃ O ∈ M0Set, x.1 = pickSD O)
        have hcov : ExpOut1 ⊆ E1 ∪ E2 := by
          intro x hx; obtain ⟨_, hxNSD, hfx⟩ := Finset.mem_filter.mp hx
          rcases (hfix1 x (fun h => hxNSD (hDJ_sub h))).mp hfx with ⟨s, hs, heq⟩ | ⟨O, hO, heq⟩
          · rw [hOddEq, Finset.mem_singleton] at hs; subst hs
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, by simpa [eO] using heq⟩)
          · rw [hOC1_eq] at hO
            refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, O, Finset.mem_filter.mpr ⟨hO, ?_⟩, heq⟩)
            by_contra hmeet; push_neg at hmeet
            have hpk : (⟨pickSD O, hWJ ((hOC O hO).1 (hpickSD O (Finset.card_pos.mp (by have := (hOC O hO).2.2.1; omega))))⟩ : J) ∈ SD := by
              simp only [pickSD, dif_pos hmeet]; exact (Classical.choose_spec hmeet).2.choose_spec
            exact hxNSD (by convert hpk using 1; exact Subtype.ext heq)
        have hE1 : E1.card ≤ 1 := (Finset.card_le_card (show E1 ⊆ {⟨eO, heOJ⟩} from fun x hx =>
          Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_filter.mp hx).2))).trans (by simp)
        have hE2 : E2.card ≤ M0Set.card := by
          refine Finset.card_le_card_of_injOn
            (fun x => if h : ∃ O ∈ M0Set, x.1 = pickSD O then Classical.choose h else ∅) ?_ ?_
          · intro x hx; have h := (Finset.mem_filter.mp hx).2; simp only [dif_pos h]; exact (Classical.choose_spec h).1
          · intro x₁ h1 x₂ h2 heq
            have he1 := (Finset.mem_filter.mp h1).2; have he2 := (Finset.mem_filter.mp h2).2
            simp only [dif_pos he1, dif_pos he2] at heq
            exact Subtype.ext ((Classical.choose_spec he1).2.trans ((congrArg pickSD heq).trans (Classical.choose_spec he2).2.symm))
        exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hE1 hE2))
      have hM1_le1 : M1Set.card ≤ ExpSD1.card := by
        let mapM1 : Finset (Fin d → ℝ) → J := fun O =>
          if h : O ∈ M1Set then
            ⟨pickSD O, hWJ ((hOC O (Finset.mem_filter.mp h).1).1
              (hpickSD O (Finset.card_pos.mp (by have := (hOC O (Finset.mem_filter.mp h).1).2.2.1; omega))))⟩
          else uJ
        refine Finset.card_le_card_of_injOn mapM1 ?_ ?_
        · intro O hO
          have hO' : O ∈ M1Set := Finset.mem_coe.mp hO
          have hOA := (Finset.mem_filter.mp hO').1; have hmeet := (Finset.mem_filter.mp hO').2
          have hpkO := hpickSD O (Finset.card_pos.mp (by have := (hOC O hOA).2.2.1; omega))
          have hpkW := (hOC O hOA).1 hpkO
          have hpkSD : (⟨pickSD O, hWJ hpkW⟩ : J) ∈ SD := by
            simp only [pickSD, dif_pos hmeet]; exact (Classical.choose_spec hmeet).2.choose_spec
          have hpkND : (⟨pickSD O, hWJ hpkW⟩ : J) ∉ DJ := fun h => (activeSet_mem_iff.mp hpkW).2 ((hDSD_mem _).mpr h)
          have hval : mapM1 O = ⟨pickSD O, hWJ hpkW⟩ := by dsimp only [mapM1]; rw [dif_pos hO']
          rw [hval]
          exact Finset.mem_filter.mpr ⟨hpkSD, hpkND, (hfix1 _ hpkND).mpr (Or.inr ⟨O, hOC1_eq.symm ▸ hOA, rfl⟩)⟩
        · intro O₁ h1 O₂ h2 heq
          have h1' : O₁ ∈ M1Set := Finset.mem_coe.mp h1
          have h2' : O₂ ∈ M1Set := Finset.mem_coe.mp h2
          have h1A := (Finset.mem_filter.mp h1').1; have h2A := (Finset.mem_filter.mp h2').1
          have hp1 := hpickSD O₁ (Finset.card_pos.mp (by have := (hOC O₁ h1A).2.2.1; omega))
          have hp2 := hpickSD O₂ (Finset.card_pos.mp (by have := (hOC O₂ h2A).2.2.1; omega))
          have hv1 : (mapM1 O₁).1 = pickSD O₁ := by dsimp only [mapM1]; rw [dif_pos h1']
          have hv2 : (mapM1 O₂).1 = pickSD O₂ := by dsimp only [mapM1]; rw [dif_pos h2']
          by_contra hne
          exact Finset.disjoint_left.mp (hOCdisj O₁ h1A O₂ h2A hne) hp1 ((hv1.symm.trans ((congrArg Subtype.val heq).trans hv2)) ▸ hp2)
      have hSD_ge2 : 2 ≤ SD.card := hDJ_card ▸ Finset.card_le_card hDJ_sub
      have hbar1_in : oddComponentsCount (J0.induce {w : J | w ∉ SD}) + ExpSD1.card ≤
          ExpOut1.card + (SD.card - DJ.card) := hbar1.1
      rw [hDJ_card] at hbar1_in
      have hM0_1 : M0Set.card = 1 := by omega
      have hM1_0 : M1Set.card = 0 := by omega
      have htight1 : oddComponentsCount (J0.induce {w : J | w ∉ SD}) = ExpOut1.card + (SD.card - DJ.card) := by
        rw [hDJ_card]; omega
      obtain ⟨_, hMat1_SD, hExp1_prop, _⟩ := hbar1.2 htight1
      obtain ⟨O, hO_eq⟩ := Finset.card_eq_one.mp hM0_1
      have hO_mem : O ∈ M0Set := hO_eq ▸ Finset.mem_singleton_self O
      have hO_A : O ∈ OddCyc := (Finset.mem_filter.mp hO_mem).1
      have hO_avoid : ∀ x ∈ O, ∀ hx : x ∈ J, (⟨x, hx⟩ : J) ∉ SD := (Finset.mem_filter.mp hO_mem).2
      obtain ⟨hOW, hOodd, hOge3, fO, hfOinj, hfOO, hfOarr⟩ := hOC O hO_A
      have hOC_eq : OddCyc = {O} := by
        have hsub : OddCyc ⊆ M0Set ∪ M1Set := fun O' hO' => by
          by_cases hm : ∃ x ∈ O', ∃ hx : x ∈ J, (⟨x, hx⟩ : J) ∈ SD
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hO', hm⟩)
          · push_neg at hm; exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hO', hm⟩)
        rw [hO_eq, Finset.card_eq_zero.mp hM1_0, Finset.union_empty] at hsub
        exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hO_A)
      have hL5 : 5 ≤ St.card := by
        have h5 := (oddCyc_selected_card hs htF hDne (hdg.2.2.2.2.2 t htF)
          (hOW.trans hWJ) hOodd hOge3 hfOinj hfOO hfOarr).2
          (fun r hB => hO_avoid (fO r) (hfOO r) _ (Finset.mem_union_left _ (Finset.mem_union_left _ hB)))
        exact h5.trans (Finset.card_le_card (Finset.filter_subset _ _))
      set vO := pickSD O
      have hvO_O : vO ∈ O := hpickSD O (Finset.card_pos.mp (by omega))
      have hvO_W : vO ∈ W := hOW hvO_O; have hvO_J : vO ∈ J := hWJ hvO_W
      have hvO_NSD : (⟨vO, hvO_J⟩ : J) ∉ SD := hO_avoid vO hvO_O hvO_J
      have hvO_ND : (⟨vO, hvO_J⟩ : J) ∉ DJ := fun h => hvO_NSD (hDJ_sub h)
      let Grem := J0.induce {w : J | w ∉ SD}
      let U_O := Grem.connectedComponentMk ⟨⟨vO, hvO_J⟩, hvO_NSD⟩
      have hvO_Exp1 : (⟨vO, hvO_J⟩ : J) ∈ ExpOut1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvO_NSD, (hfix1 _ hvO_ND).mpr (Or.inr ⟨O, hOC1_eq.symm ▸ hO_A, rfl⟩)⟩
      have heO_fix1 : mate1 ⟨eO, heOJ⟩ = ⟨eO, heOJ⟩ :=
        (hfix1 _ heOND).mpr (Or.inl ⟨sO, hOddEq ▸ Finset.mem_singleton_self sO, by simp [eO]⟩)
      have heO_NSD : (⟨eO, heOJ⟩ : J) ∉ SD := fun hSD => (hMat1_SD ⟨eO, heOJ⟩ hSD heOND).1 heO_fix1
      have heO_ne_vO : (⟨eO, heOJ⟩ : J) ≠ ⟨vO, hvO_J⟩ := by
        intro heq
        have heq' : eO = vO := congrArg Subtype.val heq
        have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
          (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
          (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
        obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (himg.symm ▸ hvO_O)
        exact fdPathAt_end hfd hsOW hsOst _ (heq'.symm ▸ hr ▸ hfOarr r)
      have heO_ne_UO : Grem.connectedComponentMk ⟨⟨eO, heOJ⟩, heO_NSD⟩ ≠ U_O := fun hcc =>
        heO_ne_vO (((hExp1_prop ⟨vO, hvO_J⟩ hvO_Exp1 hvO_NSD).2 ⟨⟨eO, heOJ⟩, heO_NSD⟩ hcc).1 heO_fix1)
      -- Second matching `mate2`: shift `mateL` on `P_even` (joining `sO` to `sE`) to expose `eE`!
      set lenE := fdPathLen hfd sE
      have hlenE_ge2 : 2 ≤ lenE := by
        have hp := fdPathLen_pos hfd hsEW hsEst; rcases hsEeven with ⟨m, hm⟩; omega
      have hPE_memW : ∀ k < lenE, fdPathAt hfd sE k ∈ W := fun k hk =>
        fdWalk_mem hfd hsEW k _ (fdPathAt_spec hfd hsEW hsEst hk)
      have hPE_nofix : ∀ (k : ℕ) (hk : k < lenE), mateL ⟨fdPathAt hfd sE k, hWJ (hPE_memW k hk)⟩ ≠ ⟨fdPathAt hfd sE k, hWJ (hPE_memW k hk)⟩ := by
        intro k hk hfx
        have hND : (⟨fdPathAt hfd sE k, hWJ (hPE_memW k hk)⟩ : J) ∉ DJ :=
          fun h => (activeSet_mem_iff.mp (hPE_memW k hk)).2 ((hDSD_mem _).mpr h)
        rcases (hfixL _ hND).mp hfx with ⟨s, hs, heq⟩ | ⟨O', hO', heq⟩
        · have hs_eq : s = sO := Finset.mem_singleton.mp (hOddEq ▸ hs)
          rw [hs_eq] at heq
          have h0 : fdPathAt hfd sO 0 = sO := fdPathAt_zero hfd hsOW hsOst
          have hpos := fdPathLen_pos hfd hsOW hsOst
          exact hOEn (fdPathAt_disjoint hfd hsOW hsOst hsEW hsEst hpos hk (h0.trans heq.symm)).1
        · have hO'_eq : O' = O := Finset.mem_singleton.mp (hOC_eq ▸ hO')
          rw [hO'_eq] at heq
          have h0 : fdPathAt hfd sE k ∈ O := by
            change fdPathAt hfd sE k = vO at heq
            rw [heq]; exact hvO_O
          have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
            (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
            (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (himg.symm ▸ h0)
          -- `sE`'s path hits `O`, impossible since `fdPathAt` reaches `fdPathEnd` with no out-arrow
          have hstep_O : ∀ n : ℕ, fdWalk (shiftArrow K {q} J F t) sE (k + n) =
              some (fO ⟨(r.1 + n) % O.card, Nat.mod_lt _ (by omega)⟩) := by
            intro n; induction n with
            | zero => simpa [Nat.mod_eq_of_lt r.2, hr] using fdPathAt_spec hfd hsEW hsEst hk
            | succ n ih =>
              rw [← Nat.add_assoc, fdWalk, ih, Option.bind_some]
              have hs_eq : finSucc (⟨(r.1 + n) % O.card, Nat.mod_lt _ (by omega)⟩ : Fin O.card) =
                  ⟨(r.1 + (n + 1)) % O.card, Nat.mod_lt _ (by omega)⟩ := by ext; simp [finSucc, Nat.add_assoc]
              rw [← hs_eq]; exact (fdNext_eq_some hfd).mpr (hfOarr _)
          have hnone : fdWalk (shiftArrow K {q} J F t) sE lenE = none := by
            unfold lenE fdPathLen; rw [dif_pos ⟨hsEW, hsEst⟩]
            exact Nat.find_spec (fdWalk_terminates hfd hsEW hsEst)
          have hsm := hstep_O (lenE - k); rw [Nat.add_sub_of_le (le_of_lt hk), hnone] at hsm
          exact absurd hsm (by simp)
      -- Use `fd_even_path_mate` to know `mateL` maps `P_even` into `P_even`!
      have hPE_closed : ∀ x : J, (∃ k < lenE, x.1 = fdPathAt hfd sE k) →
          ∃ k' < lenE, (mateL x).1 = fdPathAt hfd sE k' := by
        let mateW : (Fin d → ℝ) → (Fin d → ℝ) := fun x => if hx : x ∈ J then (mateL ⟨x, hx⟩).1 else x
        have hinvW : Function.Involutive mateW := fun x => by
          by_cases hx : x ∈ J
          · simp only [mateW, dif_pos hx, dif_pos (mateL ⟨x, hx⟩).2]; exact congrArg Subtype.val (hinvL ⟨x, hx⟩)
          · simp [mateW, hx]
        have hadjW : ∀ x, mateW x ≠ x → shiftArrow K {q} J F t x (mateW x) ∨ shiftArrow K {q} J F t (mateW x) x := by
          intro x hne
          by_cases hx : x ∈ J
          · simp only [mateW, dif_pos hx] at hne ⊢
            exact harrL ⟨x, hx⟩ (fun h => hne (congrArg Subtype.val h))
          · simp [mateW, hx] at hne
        have hpair := fd_even_path_mate hfd hinvW hadjW hsEW hsEst hsEeven
          (fun k hk => by
            simp only [mateW, dif_pos (hWJ (hPE_memW k hk))]
            exact fun h => hPE_nofix k hk (Subtype.ext h))
        intro x ⟨k, hk, hxk⟩
        have hmeq : (mateL x).1 = mateW (fdPathAt hfd sE k) := by
          simp only [mateW, dif_pos (hWJ (hPE_memW k hk))]
          exact congrArg (fun z : J => (mateL z).1) (Subtype.ext hxk)
        rw [hmeq]
        rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hm2 : k = 2 * m := by omega
          subst hm2
          have hlt2 : 2 * m + 1 < lenE := by rcases hsEeven with ⟨q0, hq0⟩; omega
          exact ⟨2 * m + 1, hlt2, (hpair m hlt2).1⟩
        · have hm2 : k = 2 * m + 1 := by omega
          subst hm2
          exact ⟨2 * m, by omega, (hpair m hk).2⟩
      have hsO_ND : (⟨sO, hsOJ⟩ : J) ∉ DJ := fun h => (activeSet_mem_iff.mp hsOW).2 ((hDSD_mem _).mpr h)
      have hsO_fixL : mateL ⟨sO, hsOJ⟩ = ⟨sO, hsOJ⟩ :=
        (hfixL _ hsO_ND).mpr (Or.inl ⟨sO, hOddEq ▸ Finset.mem_singleton_self sO, rfl⟩)
      have hsO_notPE : ∀ k < lenE, sO ≠ fdPathAt hfd sE k := fun k hk heq =>
        hOEn (fdPathAt_disjoint hfd hsOW hsOst hsEW hsEst (fdPathLen_pos hfd hsOW hsOst) hk
          ((fdPathAt_zero hfd hsOW hsOst).trans heq)).1
      let mate2 : J → J := fun x =>
        if x.1 = sO then ⟨sE, hsEJ⟩
        else if h : ∃ k < lenE, x.1 = fdPathAt hfd sE k then
          let k := Classical.choose h
          if hk0 : k = 0 then ⟨sO, hsOJ⟩
          else if hkE : k = lenE - 1 then x
          else if hko : Odd k then ⟨fdPathAt hfd sE (k + 1), hWJ (hPE_memW (k + 1) (by
            have hklt := (Classical.choose_spec h).1; omega))⟩
          else ⟨fdPathAt hfd sE (k - 1), hWJ (hPE_memW (k - 1) (by
            have hklt := (Classical.choose_spec h).1; omega))⟩
        else mateL x
      have hm2_at : ∀ k (hk : k < lenE),
          mate2 ⟨fdPathAt hfd sE k, hWJ (hPE_memW k hk)⟩ =
            if k = 0 then ⟨sO, hsOJ⟩
            else if hkE : k = lenE - 1 then ⟨fdPathAt hfd sE k, hWJ (hPE_memW k hk)⟩
            else if Odd k then ⟨fdPathAt hfd sE (k + 1), hWJ (hPE_memW (k + 1) (by omega))⟩
            else ⟨fdPathAt hfd sE (k - 1), hWJ (hPE_memW (k - 1) (by omega))⟩ := by
        intro k hk
        have hex : ∃ k' < lenE, fdPathAt hfd sE k = fdPathAt hfd sE k' := ⟨k, hk, rfl⟩
        have hkeq : Classical.choose hex = k :=
          (fdPathAt_disjoint hfd hsEW hsEst hsEW hsEst (Classical.choose_spec hex).1 hk
            (Classical.choose_spec hex).2.symm).2
        apply Subtype.ext
        dsimp only [mate2]
        rw [if_neg (hsO_notPE k hk).symm, dif_pos hex]
        by_cases hk0 : k = 0
        · rw [dif_pos (hkeq.trans hk0), if_pos hk0]
        · rw [dif_neg (fun h => hk0 (hkeq.symm.trans h)), if_neg hk0]
          by_cases hkE : k = lenE - 1
          · rw [dif_pos (hkeq.trans hkE), dif_pos hkE]
          · rw [dif_neg (fun h => hkE (hkeq.symm.trans h)), dif_neg hkE]
            by_cases hko : Odd k
            · rw [dif_pos (hkeq.symm ▸ hko), if_pos hko]
              show fdPathAt hfd sE (Classical.choose hex + 1) = fdPathAt hfd sE (k + 1)
              rw [hkeq]
            · rw [dif_neg (fun h => hko (hkeq ▸ h)), if_neg hko]
              show fdPathAt hfd sE (Classical.choose hex - 1) = fdPathAt hfd sE (k - 1)
              rw [hkeq]
      have hm2_inv : Function.Involutive mate2 := by
        intro x
        by_cases hxO : x.1 = sO
        · have hx_eq : x = ⟨sO, hsOJ⟩ := Subtype.ext hxO
          subst hx_eq
          have h1 : mate2 ⟨sO, hsOJ⟩ = ⟨sE, hsEJ⟩ := by simp [mate2]
          rw [h1]
          have h0 : (⟨sE, hsEJ⟩ : J) = ⟨fdPathAt hfd sE 0, hWJ (hPE_memW 0 (by omega))⟩ :=
            Subtype.ext (fdPathAt_zero hfd hsEW hsEst).symm
          rw [h0, hm2_at 0 (by omega)]; simp
        · by_cases hxPE : ∃ k < lenE, x.1 = fdPathAt hfd sE k
          · obtain ⟨k, hk, hxk⟩ := hxPE
            have hxeq : x = ⟨fdPathAt hfd sE k, hWJ (hPE_memW k hk)⟩ := Subtype.ext hxk
            rw [hxeq, hm2_at k hk]
            by_cases hk0 : k = 0
            · subst hk0; simp only [↓reduceIte, mate2]
              exact Subtype.ext (fdPathAt_zero hfd hsEW hsEst).symm
            · by_cases hkE : k = lenE - 1
              · rw [if_neg hk0, dif_pos hkE, hm2_at k hk, if_neg hk0, dif_pos hkE]
              · by_cases hko : Odd k
                · rw [if_neg hk0, dif_neg hkE, if_pos hko]
                  have hk1 : k + 1 < lenE := by omega
                  have hk1_ne0 : k + 1 ≠ 0 := by omega
                  have hk1_neE : k + 1 ≠ lenE - 1 := by
                    rcases hsEeven with ⟨m, hm⟩; rcases hko with ⟨a, ha⟩; omega
                  have hk1_no : ¬ Odd (k + 1) := by rcases hko with ⟨a, ha⟩; exact Nat.not_odd_iff_even.mpr ⟨a + 1, by omega⟩
                  rw [hm2_at (k + 1) hk1, if_neg hk1_ne0, dif_neg hk1_neE, if_neg hk1_no]
                  exact Subtype.ext (by simp)
                · rw [if_neg hk0, dif_neg hkE, if_neg hko]
                  have hkm : k - 1 < lenE := by omega
                  have hkm_ne0 : k - 1 ≠ 0 := by
                    rcases Nat.not_odd_iff_even.mp hko with ⟨a, ha⟩; omega
                  have hkm_neE : k - 1 ≠ lenE - 1 := by omega
                  have hkm_o : Odd (k - 1) := by
                    rcases Nat.not_odd_iff_even.mp hko with ⟨a, ha⟩; exact ⟨a - 1, by omega⟩
                  rw [hm2_at (k - 1) hkm, if_neg hkm_ne0, dif_neg hkm_neE, if_pos hkm_o]
                  exact Subtype.ext (show fdPathAt hfd sE (k - 1 + 1) = fdPathAt hfd sE k by congr 1; omega)
          · have hm_neO : (mateL x).1 ≠ sO := fun h => hxO (by
              have := congrArg mateL (Subtype.ext h : mateL x = ⟨sO, hsOJ⟩)
              rw [hinvL x, hsO_fixL] at this; exact congrArg Subtype.val this)
            have hm_notPE : ¬ ∃ k < lenE, (mateL x).1 = fdPathAt hfd sE k := fun h =>
              hxPE (by obtain ⟨k', hk', heq⟩ := hPE_closed (mateL x) h; rw [hinvL x] at heq; exact ⟨k', hk', heq⟩)
            simp only [mate2, hxO, ↓reduceIte, dif_neg hxPE, hm_neO, dif_neg hm_notPE, hinvL x]
      have hm2_Dfix : ∀ x ∈ DJ, mate2 x = x := fun x hx => by
        have h1 : x.1 ≠ sO := fun h => hsO_ND ((Subtype.ext h : x = ⟨sO, hsOJ⟩) ▸ hx)
        have h2 : ¬ ∃ k < lenE, x.1 = fdPathAt hfd sE k := by
          rintro ⟨k, hk, hxk⟩; exact (activeSet_mem_iff.mp (hPE_memW k hk)).2 (hxk ▸ (hDSD_mem x).mpr hx)
        simp [mate2, h1, h2, hDfixL x hx]
      have hm2_adj : ∀ x, mate2 x ≠ x → J0.Adj x (mate2 x) := fun x hne => by
        by_cases hxO : x.1 = sO
        · have hx_eq : x = ⟨sO, hsOJ⟩ := Subtype.ext hxO
          rw [hx_eq]; simp only [mate2, ↓reduceIte]; exact hH_to_J0 _ _ hOE
        · by_cases hxPE : ∃ k < lenE, x.1 = fdPathAt hfd sE k
          · obtain ⟨k, hk, hxk⟩ := hxPE
            have hxeq : x = ⟨fdPathAt hfd sE k, hWJ (hPE_memW k hk)⟩ := Subtype.ext hxk
            rw [hxeq, hm2_at k hk] at hne ⊢
            by_cases hk0 : k = 0
            · subst hk0; rw [if_pos rfl]
              have h0eq : (⟨fdPathAt hfd sE 0, hWJ (hPE_memW 0 hk)⟩ : J) = ⟨sE, hsEJ⟩ :=
                Subtype.ext (fdPathAt_zero hfd hsEW hsEst)
              rw [h0eq]; exact (hH_to_J0 _ _ hOE).symm
            · by_cases hkE : k = lenE - 1
              · rw [if_neg hk0, dif_pos hkE] at hne; exact False.elim (hne rfl)
              · by_cases hko : Odd k
                · rw [if_neg hk0, dif_neg hkE, if_pos hko]
                  exact hH_to_J0 _ _ (hdg.2.2.2.2.2 t htF _ _ (fdPathAt_adj hfd hsEW hsEst (by omega)))
                · rw [if_neg hk0, dif_neg hkE, if_neg hko]
                  have harr := fdPathAt_adj hfd hsEW hsEst (show k - 1 + 1 < lenE by omega)
                  have heqk : k - 1 + 1 = k := by omega
                  rw [heqk] at harr
                  exact (hH_to_J0 _ _ (hdg.2.2.2.2.2 t htF _ _ harr)).symm
          · simp only [mate2, hxO, ↓reduceIte, dif_neg hxPE] at hne ⊢
            exact hadjL x hne
      have hbar2 := involution_matching_barrier J0 SD DJ hDJ_sub mate2 hm2_inv hm2_Dfix hm2_adj
      let ExpOut2 := Finset.univ.filter (fun x : J => x ∉ SD ∧ mate2 x = x)
      have hExpOut2_sub : ExpOut2 ⊆ {⟨eE, heEJ⟩, ⟨vO, hvO_J⟩} := by
        intro x hx; obtain ⟨_, hxNSD, hfx⟩ := Finset.mem_filter.mp hx
        have hxND : x ∉ DJ := fun h => hxNSD (hDJ_sub h)
        by_cases hxO : x.1 = sO
        · simp only [mate2, hxO, ↓reduceIte] at hfx
          exact False.elim (hOEn (hxO.symm.trans (congrArg Subtype.val hfx).symm))
        · by_cases hxPE : ∃ k < lenE, x.1 = fdPathAt hfd sE k
          · obtain ⟨k, hk, hxk⟩ := hxPE
            have hxeq : x = ⟨fdPathAt hfd sE k, hWJ (hPE_memW k hk)⟩ := Subtype.ext hxk
            rw [hxeq, hm2_at k hk] at hfx
            by_cases hk0 : k = 0
            · rw [if_pos hk0] at hfx
              exact False.elim (hsO_notPE 0 (by omega) (by rw [← hk0]; exact congrArg Subtype.val hfx))
            · by_cases hkE : k = lenE - 1
              · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext (hxk.trans (by rw [hkE]; rfl))))
              · by_cases hko : Odd k
                · rw [if_neg hk0, dif_neg hkE, if_pos hko] at hfx
                  have := (fdPathAt_disjoint hfd hsEW hsEst hsEW hsEst (by omega) hk (congrArg Subtype.val hfx)).2; omega
                · rw [if_neg hk0, dif_neg hkE, if_neg hko] at hfx
                  have := (fdPathAt_disjoint hfd hsEW hsEst hsEW hsEst (by omega) hk (congrArg Subtype.val hfx)).2; omega
          · simp only [mate2, hxO, ↓reduceIte, dif_neg hxPE] at hfx
            rcases (hfixL x hxND).mp hfx with ⟨s, hs, heq⟩ | ⟨O', hO', heq⟩
            · have hs_eq : s = sO := Finset.mem_singleton.mp (hOddEq ▸ hs); subst hs_eq
              exact False.elim (hxO heq)
            · have hO'_eq : O' = O := Finset.mem_singleton.mp (hOC_eq ▸ hO'); subst hO'_eq
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext heq)))
      have hExpOut2_le : ExpOut2.card ≤ 2 := (Finset.card_le_card hExpOut2_sub).trans Finset.card_le_two
      have htight2 : oddComponentsCount (J0.induce {w : J | w ∉ SD}) = ExpOut2.card + (SD.card - DJ.card) := by
        have h1 : oddComponentsCount (J0.induce {w : J | w ∉ SD}) +
            (SD.filter (fun x : J => x ∉ DJ ∧ mate2 x = x)).card ≤ ExpOut2.card + (SD.card - DJ.card) := hbar2.1
        rw [hDJ_card] at h1 ⊢; omega
      obtain ⟨_, hMat2_SD, hExp2_prop, _⟩ := hbar2.2 htight2
      have heE_fix2 : mate2 ⟨eE, heEJ⟩ = ⟨eE, heEJ⟩ := by
        have hlt : lenE - 1 < lenE := by omega
        have heq : (⟨eE, heEJ⟩ : J) = ⟨fdPathAt hfd sE (lenE - 1), hWJ (hPE_memW (lenE - 1) hlt)⟩ := rfl
        rw [heq, hm2_at (lenE - 1) hlt, if_neg (by omega), dif_pos rfl]
      have heE_NSD : (⟨eE, heEJ⟩ : J) ∉ SD := fun hSD => (hMat2_SD ⟨eE, heEJ⟩ hSD heEND).1 heE_fix2
      have hvO_notO : vO ≠ sO := fun h => by
        have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
          (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
          (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
        obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (himg.symm ▸ hvO_O)
        have hpr := hfOarr (finPred r); rw [finSucc_finPred_eq hOge3 r, hr, h] at hpr
        exact hsOst _ hpr
      have hvO_notPE : ¬ ∃ k < lenE, vO = fdPathAt hfd sE k := by
        rintro ⟨k, hk, hvk⟩
        have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
          (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
          (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
        obtain ⟨r0, _, hr0⟩ := Finset.mem_image.mp (himg.symm ▸ hvO_O)
        have hstep_O : ∀ n : ℕ, fdWalk (shiftArrow K {q} J F t) sE (k + n) =
            some (fO ⟨(r0.1 + n) % O.card, Nat.mod_lt _ (by omega)⟩) := by
          intro n; induction n with
          | zero => simpa [Nat.mod_eq_of_lt r0.2, hr0, hvk] using fdPathAt_spec hfd hsEW hsEst hk
          | succ n ih =>
            rw [← Nat.add_assoc, fdWalk, ih, Option.bind_some]
            have hs_eq : finSucc (⟨(r0.1 + n) % O.card, Nat.mod_lt _ (by omega)⟩ : Fin O.card) =
                ⟨(r0.1 + (n + 1)) % O.card, Nat.mod_lt _ (by omega)⟩ := by ext; simp [finSucc, Nat.add_assoc]
            rw [← hs_eq]; exact (fdNext_eq_some hfd).mpr (hfOarr _)
        have hnone : fdWalk (shiftArrow K {q} J F t) sE lenE = none := by
          unfold lenE fdPathLen; rw [dif_pos ⟨hsEW, hsEst⟩]
          exact Nat.find_spec (fdWalk_terminates hfd hsEW hsEst)
        have hsm := hstep_O (lenE - k); rw [Nat.add_sub_of_le (le_of_lt hk), hnone] at hsm
        exact absurd hsm (by simp)
      have hvO_Exp2 : (⟨vO, hvO_J⟩ : J) ∈ ExpOut2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvO_NSD, ?_⟩
        simp only [mate2, hvO_notO, ↓reduceIte, dif_neg hvO_notPE]
        exact (hfixL _ hvO_ND).mpr (Or.inr ⟨O, hO_A, rfl⟩)
      have heE_ne_vO : (⟨eE, heEJ⟩ : J) ≠ ⟨vO, hvO_J⟩ := fun heq =>
        hvO_notPE ⟨lenE - 1, by omega, (congrArg Subtype.val heq).symm⟩
      have heE_ne_UO : Grem.connectedComponentMk ⟨⟨eE, heEJ⟩, heE_NSD⟩ ≠ U_O := fun hcc =>
        heE_ne_vO (((hExp2_prop ⟨vO, hvO_J⟩ hvO_Exp2 hvO_NSD).2 ⟨⟨eE, heEJ⟩, heE_NSD⟩ hcc).1 heE_fix2)
      -- Now apply `pivotal_good_net_bound` + `sparse_role_budget`!
      -- Split `EB2 = {(i, true), (j, true)}` into `EB_in := EB2 ∩ GoodRoles` and `EB_out := EB2 \ GoodRoles`!
      let GoodVerts : Finset (Fin d → ℝ) := J.filter (fun x =>
        ∃ (hx : x ∈ J) (hxN : (⟨x, hx⟩ : J) ∉ SD), Grem.connectedComponentMk ⟨⟨x, hx⟩, hxN⟩ ≠ U_O)
      let GoodRoles := ((J ×ˢ ({false, true} : Finset Bool)).filter (fun r => hasRole K {q} J F t r)).filter
        (fun r => r.1 ∈ GoodVerts)
      let EB_in := EB2 ∩ GoodRoles
      let EB_out := EB2 \ GoodRoles
      let UnchEnd : Finset (Role d) := {(eO, false), (eE, false)}
      have heO_ne_eE : eO ≠ eE := fun h => hOEn (fdPathAt_disjoint hfd hsOW hsOst hsEW hsEst
        (by have := fdPathLen_pos hfd hsOW hsOst; omega) (by omega) h).1
      have hUnchEnd_card : UnchEnd.card = 2 := Finset.card_pair (by simp [heO_ne_eE])
      have hUnch_disj_EB : Disjoint UnchEnd EB_in := by
        rw [Finset.disjoint_left]; intro r h1 h2
        have hEB := (Finset.mem_inter.mp h2).1
        rcases Finset.mem_insert.mp h1 with rfl | h1'
        · simp [EB2] at hEB
        · rw [Finset.mem_singleton.mp h1'] at hEB; simp [EB2] at hEB
      have hChg_mate1 : ∀ e ∈ chargingArrows ρ, ρ.termS e = t →
          ∀ (h1 : e.2.2 ∈ J) (h2 : e.2.1 ∈ J),
            mate1 ⟨e.2.2, h1⟩ = ⟨e.2.1, h2⟩ ∧ mate1 ⟨e.2.1, h2⟩ = ⟨e.2.2, h1⟩ := by
        intro e heC het h1 h2
        have h2vt : isTwoVertexPath K {q} J F t e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
        have hsS : e.2.2 ∈ Starts := Finset.mem_filter.mpr ⟨h2vt.1.2.1, h2vt.2.1⟩
        have hlen2 := hChg_len2 e.2.2 (Finset.mem_filter.mpr ⟨hsS, e, heC, het, rfl⟩)
        have hend_eq : fdPathEnd hfd e.2.2 = e.2.1 := by
          have hspec := fdPathAt_spec hfd h2vt.1.2.1 h2vt.2.1 (k := 1) (by omega)
          have h1w : fdWalk (shiftArrow K {q} J F t) e.2.2 1 = some e.2.1 := by
            simp [fdWalk, (fdNext_eq_some hfd).mpr h2vt.1]
          simpa [fdPathEnd, hlen2] using Option.some.inj (hspec.symm.trans h1w)
        have ⟨hm1, hm2⟩ := h2m1 e.2.2 hsS hlen2 h1 (hend_eq.symm ▸ h2)
        simpa [hend_eq] using And.intro hm1 hm2
      have hnet := pivotal_good_net_bound hd hK hJ hq hqJ hTFJ hF hs.1 ρ htF SD
        (fun x hx => by
          simp only [SD, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with ((hB | (rfl | rfl)) | hXD)
          · exact Or.inl hB
          · exact Or.inr (Or.inl huD)
          · exact Or.inr (Or.inl hvD)
          · exact Or.inr (Or.inr (hXDX hXD)))
        (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx))
        (fun x hx => hDJ_sub ((hDSD_mem x).mp hx))
        U_O
        (fun e heC het h1 h2 ⟨h1SD, h2SD⟩ => by
          have h1ND : (⟨e.2.2, h1⟩ : J) ∉ DJ := fun h =>
            (activeSet_mem_iff.mp (het ▸ (Finset.mem_filter.mp heC).2).1.2.1).2 ((hDSD_mem _).mpr h)
          have hnot := (hMat1_SD ⟨e.2.2, h1⟩ h1SD h1ND).2
          rw [(hChg_mate1 e heC het h1 h2).1] at hnot; exact hnot h2SD)
        (fun e heC het h1 h2 h1SD h2NSD hcc => by
          have h := ((hExp1_prop ⟨vO, hvO_J⟩ hvO_Exp1 hvO_NSD).2 ⟨⟨e.2.1, h2⟩, h2NSD⟩ hcc).2
          rw [(hChg_mate1 e heC het h1 h2).2] at h; exact h h1SD)
        (fun e heC het h1 h2 h2SD h1NSD hcc => by
          have h := ((hExp1_prop ⟨vO, hvO_J⟩ hvO_Exp1 hvO_NSD).2 ⟨⟨e.2.2, h1⟩, h1NSD⟩ hcc).2
          rw [(hChg_mate1 e heC het h1 h2).1] at h; exact h h2SD)
        (UnchEnd ∪ EB_in)
        (fun r hr => by
          rcases Finset.mem_union.mp hr with hr1 | hr2
          · rcases Finset.mem_insert.mp hr1 with rfl | hr1'
            · refine ⟨⟨heOJ, Or.inr ⟨heOW, fdPathAt_end hfd hsOW hsOst⟩⟩, ⟨heOJ, heO_NSD, heO_ne_UO⟩, ?_⟩
              rintro ⟨e, heC, het, ⟨hT, _⟩ | ⟨_, heq⟩⟩
              · exact Bool.noConfusion hT
              · have h2vt : isTwoVertexPath K {q} J F t e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
                have he22S : e.2.2 ∈ Starts := Finset.mem_filter.mpr ⟨h2vt.1.2.1, h2vt.2.1⟩
                have he22C : e.2.2 ∈ ChgStarts := Finset.mem_filter.mpr ⟨he22S, e, heC, het, rfl⟩
                have hlen2 := hChg_len2 e.2.2 he22C
                have hend2 : fdPathEnd hfd e.2.2 = e.2.1 := by
                  have hspec := fdPathAt_spec hfd h2vt.1.2.1 h2vt.2.1 (k := 1) (by omega)
                  have h1w : fdWalk (shiftArrow K {q} J F t) e.2.2 1 = some e.2.1 := by
                    simp [fdWalk, (fdNext_eq_some hfd).mpr h2vt.1]
                  simpa [fdPathEnd, hlen2] using Option.some.inj (hspec.symm.trans h1w)
                have hEqS := (fdPathAt_disjoint hfd hsOW hsOst h2vt.1.2.1 h2vt.2.1
                  (by have := fdPathLen_pos hfd hsOW hsOst; omega) (by omega) (heq.trans hend2.symm)).1
                rw [hEqS] at hsOodd
                have := hChg_len2 e.2.2 he22C; rw [this] at hsOodd
                exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ hsOodd
            · rw [Finset.mem_singleton.mp hr1']
              refine ⟨⟨heEJ, Or.inr ⟨heEW, fdPathAt_end hfd hsEW hsEst⟩⟩, ⟨heEJ, heE_NSD, heE_ne_UO⟩, ?_⟩
              rintro ⟨e, heC, het, ⟨hT, _⟩ | ⟨_, heq⟩⟩
              · exact Bool.noConfusion hT
              · have h2vt : isTwoVertexPath K {q} J F t e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
                have he22S : e.2.2 ∈ Starts := Finset.mem_filter.mpr ⟨h2vt.1.2.1, h2vt.2.1⟩
                have he22C : e.2.2 ∈ ChgStarts := Finset.mem_filter.mpr ⟨he22S, e, heC, het, rfl⟩
                have hlen2 := hChg_len2 e.2.2 he22C
                have hend2 : fdPathEnd hfd e.2.2 = e.2.1 := by
                  have hspec := fdPathAt_spec hfd h2vt.1.2.1 h2vt.2.1 (k := 1) (by omega)
                  have h1w : fdWalk (shiftArrow K {q} J F t) e.2.2 1 = some e.2.1 := by
                    simp [fdWalk, (fdNext_eq_some hfd).mpr h2vt.1]
                  simpa [fdPathEnd, hlen2] using Option.some.inj (hspec.symm.trans h1w)
                have hEqS := (fdPathAt_disjoint hfd hsEW hsEst h2vt.1.2.1 h2vt.2.1
                  (by omega) (by omega) (heq.trans hend2.symm)).1
                exact hsE_NC (hEqS ▸ he22C)
          · obtain ⟨hrEB, hrG⟩ := Finset.mem_inter.mp hr2
            have hrRole := (Finset.mem_filter.mp (Finset.mem_filter.mp hrG).1).2
            have hrGV := (Finset.mem_filter.mp (Finset.mem_filter.mp hrG).2).2
            refine ⟨hrRole, hrGV, ?_⟩
            rintro ⟨e, heC, het, ⟨_, h1⟩ | ⟨hF', _⟩⟩
            · rcases Finset.mem_insert.mp hrEB with rfl | h2
              · exact hiUnch ⟨e, heC, het, h1.symm⟩
              · rw [Finset.mem_singleton.mp h2] at h1; exact hjUnch ⟨e, heC, het, h1.symm⟩
            · rcases Finset.mem_insert.mp hrEB with rfl | h2
              · exact Bool.noConfusion hF'
              · rw [Finset.mem_singleton.mp h2] at hF'; exact Bool.noConfusion hF')
      -- `GoodRoles` disjoint from `ExtImg`
      have hO_cc_UO : ∀ x ∈ O, ∀ (hxJ : x ∈ J) (hxN : (⟨x, hxJ⟩ : J) ∉ SD),
          Grem.connectedComponentMk ⟨⟨x, hxJ⟩, hxN⟩ = U_O := by
        have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
          (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
          (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
        have hstep : ∀ r : Fin O.card,
            Grem.connectedComponentMk ⟨⟨fO r, hWJ (hOW (hfOO r))⟩, hO_avoid (fO r) (hfOO r) _⟩ =
            Grem.connectedComponentMk ⟨⟨fO (finSucc r), hWJ (hOW (hfOO (finSucc r)))⟩, hO_avoid _ (hfOO _) _⟩ :=
          fun r => cc_adj (hH_to_J0 _ _ (hdg.2.2.2.2.2 t htF _ _ (hfOarr r)))
        have h0 : ∀ n : ℕ, (hn : n < O.card) →
            Grem.connectedComponentMk ⟨⟨fO ⟨0, by omega⟩, hWJ (hOW (hfOO _))⟩, hO_avoid _ (hfOO _) _⟩ =
            Grem.connectedComponentMk ⟨⟨fO ⟨n, hn⟩, hWJ (hOW (hfOO _))⟩, hO_avoid _ (hfOO _) _⟩ := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ n ih =>
            intro hn
            have hs_eq : finSucc (⟨n, by omega⟩ : Fin O.card) = ⟨n + 1, hn⟩ := by
              ext; simp [finSucc, Nat.mod_eq_of_lt hn]
            exact (ih (by omega)).trans (hs_eq ▸ hstep ⟨n, by omega⟩)
        obtain ⟨rv, _, hrv⟩ := Finset.mem_image.mp (himg.symm ▸ hvO_O)
        intro x hxO hxJ hxN
        obtain ⟨rx, _, hrx⟩ := Finset.mem_image.mp (himg.symm ▸ hxO)
        have h1 := (h0 rx.1 rx.2).symm.trans (h0 rv.1 rv.2)
        have he1 : (⟨⟨fO rx, hWJ (hOW (hfOO rx))⟩, hO_avoid (fO rx) (hfOO rx) _⟩ : {w : J // w ∉ SD}) = ⟨⟨x, hxJ⟩, hxN⟩ :=
          Subtype.ext (Subtype.ext hrx)
        have he2 : (⟨⟨fO rv, hWJ (hOW (hfOO rv))⟩, hO_avoid (fO rv) (hfOO rv) _⟩ : {w : J // w ∉ SD}) = ⟨⟨vO, hvO_J⟩, hvO_NSD⟩ :=
          Subtype.ext (Subtype.ext hrv)
        show Grem.connectedComponentMk ⟨⟨x, hxJ⟩, hxN⟩ = Grem.connectedComponentMk ⟨⟨vO, hvO_J⟩, hvO_NSD⟩
        rw [← he1, ← he2]; exact h1
      have hGood_disj_ext : ∀ e ∈ selectedArrows K q J F B X, e.1 = t →
          ¬ isTwoVertexPath K {q} J F (ρ.termS e) e.2.2 e.2.1 → ρ.extRole e ∉ GoodRoles := by
        intro e heS het henc hrG
        obtain ⟨_, _, _, k, f, r₀, hfcyc, hfarr, he1, he2, _⟩ := Finset.mem_filter.mp heS
        obtain ⟨O', hO'L, hO'mem⟩ := hOCall k (fun r => (f r).1) hfcyc.1 hfcyc.2.1
          (fun r₁ r₂ h => hfcyc.2.2.1 (Subtype.ext h)) (fun r => het ▸ hfarr r)
        rw [hOC_eq, Finset.mem_singleton] at hO'L; subst O'
        have he1O : e.2.1 ∈ O := he1 ▸ hO'mem r₀
        have he2O : e.2.2 ∈ O := he2 ▸ hO'mem (finSucc r₀)
        obtain ⟨_, hrJ, hrN, hrU⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hrG).2
        have hex := ρ.ext_spec e heS henc
        cases hrb : (ρ.extRole e).2
        · simp only [hrb, ↓reduceIte] at hex
          have hH : (unblockedGraph K {q} J).Adj ⟨(ρ.extRole e).1, hrJ⟩ ⟨e.2.2, hWJ (hOW he2O)⟩ :=
            ⟨hex.2.2.2.2.2.1, hex.2.2.2.2.2.2.1⟩
          have hadjG : Grem.Adj ⟨⟨(ρ.extRole e).1, hrJ⟩, hrN⟩ ⟨⟨e.2.2, hWJ (hOW he2O)⟩, hO_avoid e.2.2 he2O _⟩ :=
            hH_to_J0 _ _ hH
          exact hrU ((cc_adj hadjG).trans (hO_cc_UO e.2.2 he2O _ _))
        · simp only [hrb, Bool.true_eq_false, ↓reduceIte] at hex
          have hH : (unblockedGraph K {q} J).Adj ⟨e.2.1, hWJ (hOW he1O)⟩ ⟨(ρ.extRole e).1, hrJ⟩ :=
            ⟨hex.2.2.2.2.2.1, hex.2.2.2.2.2.2.1⟩
          have hadjG : Grem.Adj ⟨⟨e.2.1, hWJ (hOW he1O)⟩, hO_avoid e.2.1 he1O _⟩ ⟨⟨(ρ.extRole e).1, hrJ⟩, hrN⟩ :=
            hH_to_J0 _ _ hH
          exact hrU ((cc_adj hadjG).symm.trans (hO_cc_UO e.2.1 he1O _ _))
      have hbud := sparse_role_budget hd hK hJ hq hqJ hTFJ hF
        (fun e he => selected_selectable e he) ρ htF GoodRoles EB_out
        (Finset.filter_subset _ _) ((Finset.sdiff_subset).trans hEB2_sub)
        hGood_disj_ext (fun e heS het henc hr => hEB2_notExt e heS het henc (Finset.sdiff_subset hr))
        Finset.sdiff_disjoint
        (fun e heC het => ⟨fun x h1 h2 hr => (hEB2_notSupp e heC het).1 x h1 h2 (Finset.sdiff_subset hr),
          fun z h1 h2 hr => (hEB2_notSupp e heC het).2 z h1 h2 (Finset.sdiff_subset hr)⟩)
        (UnchEnd ∪ EB_in).card hnet
      rw [Finset.card_union_of_disjoint hUnch_disj_EB, hUnchEnd_card] at hbud
      have hEB_sp : EB_out.card + EB_in.card = 2 := by
        have h1 := Finset.card_sdiff_add_card_inter EB2 GoodRoles
        change EB_out.card + EB_in.card = EB2.card at h1; omega
      change St.card + EB_out.card + (2 + EB_in.card) ≤ sent ρ t + 2 * (D.card + uncharged ρ t) at hbud
      omega
  -- Now split on parity of `fdPathLen hfd i` and `fdPathLen hfd j`!
  by_cases hiOdd : Odd (fdPathLen hfd i) <;> by_cases hjOdd : Odd (fdPathLen hfd j)
  · -- Case 1: BOTH odd! Join `i` and `j` via `mate'(i) = j, mate'(j) = i`!
    let iJ : J := ⟨i, hiJ⟩; let jJ : J := ⟨j, hjJ⟩
    have hiND : iJ ∉ DJ := fun h => (activeSet_mem_iff.mp hiW).2 ((hDSD_mem iJ).mpr h)
    have hjND : jJ ∉ DJ := fun h => (activeSet_mem_iff.mp hjW).2 ((hDSD_mem jJ).mpr h)
    have hiFix : mateL iJ = iJ := (hfixL iJ hiND).mpr (Or.inl ⟨i, Finset.mem_filter.mpr ⟨hiS, hiOdd⟩, rfl⟩)
    have hjFix : mateL jJ = jJ := (hfixL jJ hjND).mpr (Or.inl ⟨j, Finset.mem_filter.mpr ⟨hjS, hjOdd⟩, rfl⟩)
    let m : J → J := fun x => if x = iJ then jJ else if x = jJ then iJ else mateL x
    have hiJ_ne_jJ : iJ ≠ jJ := fun h => hij_ne (congrArg Subtype.val h)
    have hm_inv : Function.Involutive m := by
      intro x
      by_cases hxi : x = iJ
      · subst x; simp [m, hiJ_ne_jJ, hiJ_ne_jJ.symm]
      · by_cases hxj : x = jJ
        · subst x; simp [m, hiJ_ne_jJ, hiJ_ne_jJ.symm]
        · have hmi : mateL x ≠ iJ := fun h => hxi (by rw [← hinvL x, h, hiFix])
          have hmj : mateL x ≠ jJ := fun h => hxj (by rw [← hinvL x, h, hjFix])
          simp [m, hxi, hxj, hmi, hmj, hinvL x]
    have hm_Dfix : ∀ x ∈ DJ, m x = x := fun x hx => by
      have h1 : x ≠ iJ := fun h => hiND (h ▸ hx)
      have h2 : x ≠ jJ := fun h => hjND (h ▸ hx)
      simp [m, h1, h2, hDfixL x hx]
    have hm_adj : ∀ x, m x ≠ x → J0.Adj x (m x) := fun x hne => by
      by_cases hxi : x = iJ
      · subst x; simp only [m, ↓reduceIte]; exact hH_to_J0 _ _ hij
      · by_cases hxj : x = jJ
        · subst x; simp only [m, hiJ_ne_jJ.symm, ↓reduceIte]; exact (hH_to_J0 _ _ hij).symm
        · simp only [m, hxi, hxj, ↓reduceIte] at hne ⊢; exact hadjL x hne
    have hm_fix : ∀ x : J, x ∉ DJ → (m x = x ↔ ∃ O ∈ OddCyc, x.1 = pickSD O) := fun x hxND => by
      by_cases hxi : x = iJ
      · subst x; simp only [m, ↓reduceIte, hiJ_ne_jJ.symm, false_iff]
        rintro ⟨O, hO, hxo⟩
        have ⟨_, _, hge3, fO, hfinj, hfO, hfarr⟩ := hOC O hO
        have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
          (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfO r)
          (by rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin])
        obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (himg.symm ▸ hxo ▸ hpickSD O (Finset.card_pos.mp (by omega)))
        have hpr := hfarr (finPred r); rw [finSucc_finPred_eq hge3 r, hr] at hpr
        exact hiStart.2 _ hpr
      · by_cases hxj : x = jJ
        · subst x; simp only [m, hiJ_ne_jJ.symm, ↓reduceIte, hiJ_ne_jJ, false_iff]
          rintro ⟨O, hO, hxo⟩
          have ⟨_, _, hge3, fO, hfinj, hfO, hfarr⟩ := hOC O hO
          have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
            (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfO r)
            (by rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin])
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (himg.symm ▸ hxo ▸ hpickSD O (Finset.card_pos.mp (by omega)))
          have hpr := hfarr (finPred r); rw [finSucc_finPred_eq hge3 r, hr] at hpr
          exact hjStart.2 _ hpr
        · simp only [m, hxi, hxj, ↓reduceIte]
          rw [hfixL x hxND]
          constructor
          · rintro (⟨s, hsO, heq⟩ | hO)
            · rcases Finset.mem_insert.mp (hOdd_sub_ij hsO) with rfl | hsj
              · exact False.elim (hxi (Subtype.ext heq))
              · exact False.elim (hxj (Subtype.ext (heq.trans (Finset.mem_singleton.mp hsj))))
            · exact hO
          · exact Or.inr
    exact hno_zero_path_mate m hm_inv hm_Dfix hm_adj hm_fix
  · -- Case 2: `i` odd, `j` even!
    have hOddEq : OddStarts = {i} := by
      refine Finset.Subset.antisymm (fun s hs => ?_) (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hiS, hiOdd⟩))
      rcases Finset.mem_insert.mp (hOdd_sub_ij hs) with hsi | h2
      · exact Finset.mem_singleton.mpr hsi
      · rw [Finset.mem_singleton.mp h2] at hs; exact False.elim (hjOdd (Finset.mem_filter.mp hs).2)
    exact hone_odd_even i j hiJ hjJ hij hiS hjS hjNC hij_ne hiOdd (Nat.not_odd_iff_even.mp hjOdd) hOddEq
  · -- Case 3: `i` even, `j` odd!
    have hOddEq : OddStarts = {j} := by
      refine Finset.Subset.antisymm (fun s hs => ?_) (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hjS, hjOdd⟩))
      rcases Finset.mem_insert.mp (hOdd_sub_ij hs) with hsi | h2
      · rw [hsi] at hs; exact False.elim (hiOdd (Finset.mem_filter.mp hs).2)
      · exact h2
    exact hone_odd_even j i hjJ hiJ hij.symm hjS hiS hiNC hij_ne.symm hjOdd (Nat.not_odd_iff_even.mp hiOdd) hOddEq
  · -- Case 4: BOTH even! `OddStarts = ∅`!
    have hOddEmp : OddStarts = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr; intro s hs
      rcases Finset.mem_insert.mp (hOdd_sub_ij hs) with rfl | h2
      · exact hiOdd (Finset.mem_filter.mp hs).2
      · rw [Finset.mem_singleton.mp h2] at hs; exact hjOdd (Finset.mem_filter.mp hs).2
    exact hno_zero_path_mate mateL hinvL hDfixL hadjL (fun x hxND => by
      rw [hfixL x hxND, hOddEmp]; simp)

/-- Multi-neighbor patch bound: at a patch `Ω, bad` near `i ∈ J` (from `lemma_multi_neighbor_patch`)
where `deg_{H[J]}(i) ≥ 3`, if `t ∈ F ∩ Ω` has `gain ρ t = 0` and no exclusive inactive pair in `J`,
then `D.card = 2`, `uncharged ρ t = 2`, `sent ρ t = 0`, `deg_{H[J]}(i) ≤ EB.card ≤ 4`,
and `EB` consists of `≥ 3` active unsuppressed start roles in `{i} ∪ N_{H[J]}(i)` (disjoint from `ExtImg`). -/
private lemma multi_neighbor_deg_bound (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {C J F : Finset (Fin d → ℝ)} {q i : Fin d → ℝ}
    {Ω : Set (Fin d → ℝ)} {bad : Option (Fin d → ℝ)}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqC : q ∉ C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hJC : J ⊆ C) (hEven : Even J.card)
    (hF : (F : Set (Fin d → ℝ)) ⊆ interior K)
    {useLJ : Bool} {B X : Finset J}
    (hs : IsSparseBarrier K q J useLJ B X)
    (hiJ : i ∈ J)
    (hMulti : ∀ j ∈ C, AreCompatible K i j → (∀ q' ∈ ({q} : Finset (Fin d → ℝ)), i + j - q' ∉ K) →
      (∀ b, bad = some b → j ≠ b) → PatchExclusionsHold K {q} C i j Ω)
    (ρ : RolesAssignment K {q} J F (selectedArrows K q J F B X))
    {t : Fin d → ℝ} (htF : t ∈ F) (htΩ : t ∈ Ω)
    (hno_exc : ∀ u ∈ J, (t, u) ∉ exclusivePairs K C q J F Ω)
    (hg0 : gain ρ t = 0)
    (hdeg3 : 3 ≤ (Finset.univ.filter (fun u : J => (unblockedGraph K {q} J).Adj ⟨i, hiJ⟩ u)).card) :
    let Ni := Finset.univ.filter (fun u : J => (unblockedGraph K {q} J).Adj ⟨i, hiJ⟩ u)
    let GoodN := Ni.filter (fun u => ∀ b, bad = some b → u.1 ≠ b)
    let EB := insert i (GoodN.image Subtype.val)
    Ni.card ≤ EB.card ∧ EB.card ≤ 4 ∧
    (inactiveSet K {q} J t).card = 2 ∧ uncharged ρ t = 2 ∧ sent ρ t = 0 ∧
    (∀ x ∈ EB, x ∈ activeSet K {q} J t ∧ isPathStart K {q} J F t x) ∧
    (∀ e ∈ selectedArrows K q J F B X, e.1 = t →
      ¬ isTwoVertexPath K {q} J F (ρ.termS e) e.2.2 e.2.1 →
      ∀ x ∈ EB, ρ.extRole e ≠ (x, true)) ∧
    (∀ e ∈ chargingArrows ρ, ρ.termS e = t →
      ∀ z, z ≠ e.2.1 → shiftArrow K {q} J F e.1 e.2.2 z → z ∉ EB) ∧
    ((selectedArrows K q J F B X).filter (fun e => e.1 = t)).card + EB.card ≤ 8 := by
  classical
  have hJ : (J : Set (Fin d → ℝ)) ⊆ frontier K := fun _ hx => hC (hJC hx)
  have hqJ : q ∉ J := fun h => hqC (hJC h)
  have hQ : (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K := by simpa using hq
  have hdis : Disjoint ({q} : Finset (Fin d → ℝ)) J := by simp [hqJ]
  have hTFJ : IsTriangleFree (compatGraph K J) := triangle_free_subset hJC hTF
  have hdg := lemma_midpoint_digraph hd hK hQ hJ hdis hTFJ hF
  let Ni := Finset.univ.filter (fun u : J => (unblockedGraph K {q} J).Adj ⟨i, hiJ⟩ u)
  let GoodN := Ni.filter (fun u => ∀ b, bad = some b → u.1 ≠ b)
  let EB := insert i (GoodN.image Subtype.val)
  have hGood_ge : Ni.card - 1 ≤ GoodN.card := by
    cases bad with
    | none =>
      have : GoodN = Ni := by ext u; simp [GoodN]
      rw [this]; omega
    | some b =>
      have hsub : Ni \ GoodN ⊆ Ni.filter (fun u : J => u.1 = b) := by
        intro u hu; obtain ⟨huN, huNG⟩ := Finset.mem_sdiff.mp hu
        refine Finset.mem_filter.mpr ⟨huN, ?_⟩
        by_contra hne; exact huNG (Finset.mem_filter.mpr ⟨huN, fun b' hb' => by injection hb' with h'; exact h' ▸ hne⟩)
      have hle1 : (Ni.filter (fun u : J => u.1 = b)).card ≤ 1 := by
        by_contra hgt
        obtain ⟨u₁, h1, u₂, h2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Ni.filter (fun u : J => u.1 = b)).card)
        exact h12 (Subtype.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
      have hsd := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun u : J => ∀ b', some b = some b' → u.1 ≠ b') Ni)
      have hle := (Finset.card_le_card hsub).trans hle1
      change (Ni \ GoodN).card + GoodN.card = Ni.card at hsd
      omega
  have hdeg3' : 3 ≤ Ni.card := hdeg3
  have hi_not_img : i ∉ GoodN.image Subtype.val := by
    intro h; obtain ⟨u, hu, hui⟩ := Finset.mem_image.mp h
    have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    exact (unblockedGraph K {q} J).loopless.irrefl ⟨i, hiJ⟩ ((Subtype.ext hui : u = ⟨i, hiJ⟩) ▸ hadj)
  have hEB_card : EB.card = 1 + GoodN.card := by
    rw [Finset.card_insert_of_notMem hi_not_img, Finset.card_image_of_injective _ Subtype.val_injective]; omega
  have hNi_le_EB : Ni.card ≤ EB.card := by omega
  have hGood_ne : GoodN.Nonempty := Finset.card_pos.mp (by omega)
  have hP_for : ∀ u ∈ GoodN, PatchExclusionsHold K {q} C i u.1 Ω := fun u hu => by
    have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    exact hMulti u.1 (hJC u.2) hadj.1 hadj.2 (Finset.mem_filter.mp hu).2
  have hEB_act : ∀ x ∈ EB, x ∈ activeSet K {q} J t := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · obtain ⟨u0, hu0⟩ := hGood_ne
      by_contra hna
      exact hno_exc x hiJ ((patch_inactive_exclusive hJC hiJ u0.2 (hP_for u0 hu0) htF htΩ).1 hna)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx'
      by_contra hna
      exact hno_exc u.1 u.2 ((patch_inactive_exclusive hJC hiJ u.2 (hP_for u hu) htF htΩ).2 hna)
  have hiW : i ∈ activeSet K {q} J t := hEB_act i (Finset.mem_insert_self _ _)
  have hEB_start : ∀ x ∈ EB, isPathStart K {q} J F t x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · obtain ⟨u0, hu0⟩ := hGood_ne
      exact (patch_exclusions_roles hd hK hC hq hqC hTF hJC hF hiJ u0.2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hu0).1).2 (hP_for u0 hu0) ρ htF htΩ hiW (hEB_act u0.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu0)))).1
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx'
      exact (patch_exclusions_roles hd hK hC hq hqC hTF hJC hF hiJ u.2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2 (hP_for u hu) ρ htF htΩ hiW (hEB_act u.1 hx)).2.1
  have hEB_notExt : ∀ e ∈ selectedArrows K q J F B X, e.1 = t →
      ¬ isTwoVertexPath K {q} J F (ρ.termS e) e.2.2 e.2.1 →
      ∀ x ∈ EB, ρ.extRole e ≠ (x, true) := by
    intro e heS het henc x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · obtain ⟨u0, hu0⟩ := hGood_ne
      exact ((patch_exclusions_roles hd hK hC hq hqC hTF hJC hF hiJ u0.2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hu0).1).2 (hP_for u0 hu0) ρ htF htΩ hiW (hEB_act u0.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu0)))).2.2.2.1 e heS het henc).1
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx'
      exact ((patch_exclusions_roles hd hK hC hq hqC hTF hJC hF hiJ u.2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2 (hP_for u hu) ρ htF htΩ hiW (hEB_act u.1 hx)).2.2.2.1 e heS het henc).2
  have hEB_notSupp : ∀ e ∈ chargingArrows ρ, ρ.termS e = t →
      ∀ z, z ≠ e.2.1 → shiftArrow K {q} J F e.1 e.2.2 z → z ∉ EB := by
    intro e heC het z hza hbz hzEB
    rcases Finset.mem_insert.mp hzEB with rfl | hz'
    · obtain ⟨u0, hu0⟩ := hGood_ne
      exact ((patch_exclusions_roles hd hK hC hq hqC hTF hJC hF hiJ u0.2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hu0).1).2 (hP_for u0 hu0) ρ htF htΩ hiW (hEB_act u0.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu0)))).2.2.2.2.1 e heC het z hza hbz).1 rfl
    · obtain ⟨u, hu, hzu⟩ := Finset.mem_image.mp hz'
      exact ((patch_exclusions_roles hd hK hC hq hqC hTF hJC hF hiJ u.2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2 (hP_for u hu) ρ htF htΩ hiW (hEB_act u.1 (hzu ▸ hzEB))).2.2.2.2.1 e heC het z hza hbz).2 hzu.symm
  -- Start-role budget gives `EB.card ≤ D.card + uncharged ρ t`
  have hEB_le := start_roles_budget hd hK hJ hq hqJ hTFJ hF
    (fun e he => selected_selectable e he) ρ htF EB
    (fun x hx => ⟨(activeSet_mem_iff.mp (hEB_act x hx)).1, Or.inr (hEB_start x hx)⟩) hEB_notSupp
  have hD_le2 := inactive_le_two hTFJ q t
  have hbal := sparse_pointwise_balance hd hK hJ hq hqJ hTFJ hEven hF hs ρ t htF
  unfold gain at hg0
  have hD2 : (inactiveSet K {q} J t).card = 2 := by omega
  -- Role budget with `ExtraBlocked := EB.image (fun x => (x, true))`
  let EBr := EB.image (fun x => (x, true))
  have hEBr_card : EBr.card = EB.card := Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  have hbud := sparse_role_budget hd hK hJ hq hqJ hTFJ hF
    (fun e he => selected_selectable e he) ρ htF ∅ EBr
    (Finset.empty_subset _)
    (fun r hr => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      have hxJ := (activeSet_mem_iff.mp (hEB_act x hx)).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxJ, by simp⟩, hxJ, Or.inr (hEB_start x hx)⟩)
    (fun _ _ _ _ => Finset.notMem_empty _)
    (fun e heS het henc hr => by
      obtain ⟨x, hx, hrx⟩ := Finset.mem_image.mp hr
      exact hEB_notExt e heS het henc x hx hrx.symm)
    (Finset.disjoint_empty_right _)
    (fun e heC het => ⟨fun x _ _ h => by obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h; simp at hy,
      fun z hza hbz h => by
        obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp h
        have hyz' : y = z := congrArg Prod.fst hyz
        exact hEB_notSupp e heC het z hza hbz (hyz' ▸ hy)⟩)
    0 (by simp)
  rw [hEBr_card] at hbud
  -- Rule out `uncharged ρ t = 1` (since `D = 2, g = 1` forces `M0 ≥ 1`, hence `5 ≤ St.card`,
  -- contradicting `St.card + EB.card ≤ sent + 2 * (2 + 1) = 7` with `3 ≤ EB.card`!)
  have hunch2 : uncharged ρ t = 2 := by
    by_contra hne
    have hg1 : uncharged ρ t = 1 := by omega
    have hsent1 : sent ρ t = 1 := by omega
    -- Show `5 ≤ St.card` via `involution_matching_barrier`!
    let W := activeSet K {q} J t
    let D := inactiveSet K {q} J t
    have hD2' : D.card = 2 := hD2
    have hWJ : W ⊆ J := fun x hx => (activeSet_mem_iff.mp hx).1
    have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
    have hfd : FuncDigraph W (shiftArrow K {q} J F t) :=
      ⟨fun _ _ h => h.2.1, fun _ _ h => h.1, fun _ h => h.2.2.1 rfl,
       hdg.2.2.2.1 t htF, hdg.2.2.2.2.1 t htF⟩
    obtain ⟨u, v, huv, hDuv⟩ := Finset.card_eq_two.mp hD2'
    have huD : u ∈ D := hDuv ▸ Finset.mem_insert_self u {v}
    have hvD : v ∈ D := hDuv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    have huJ : u ∈ J := (inactive_light huD).1; have hvJ : v ∈ J := (inactive_light hvD).1
    obtain ⟨XD, _, hSD_bound⟩ := hs.2.1 ⟨u, huJ⟩ ⟨v, hvJ⟩ (inactive_supported_pair hq (hF htF) huD hvD huv)
    let uJ : J := ⟨u, huJ⟩; let vJ : J := ⟨v, hvJ⟩
    let SD : Finset J := B ∪ {uJ, vJ} ∪ XD
    let DJ : Finset J := {uJ, vJ}
    have hDJ_card : DJ.card = 2 := Finset.card_pair (fun h => huv (congrArg Subtype.val h))
    have hDJ_sub : DJ ⊆ SD := fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)
    have hDSD_mem : ∀ x : J, x.1 ∈ D ↔ x ∈ DJ := fun x => by
      simp only [DJ, hDuv, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.imp Subtype.ext Subtype.ext, fun h => h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
    let J0 := if useLJ then supportedUnblockedGraph K q J else unblockedGraph K {q} J
    have hSD_le_odd : SD.card ≤ oddComponentsCount (J0.induce {w : J | w ∉ SD}) := by
      dsimp only at hSD_bound; convert hSD_bound using 1
      · congr 1; ext x; simp [SD, uJ, vJ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      · exact oddComponentsCount_induce_congr (by ext x; simp [SD, uJ, vJ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton])
    let pickSD : Finset (Fin d → ℝ) → Fin d → ℝ := fun O =>
      if h1 : ∃ x ∈ O, ∃ hx : x ∈ J, (⟨x, hx⟩ : J) ∈ SD then Classical.choose h1
      else if h2 : O.Nonempty then Classical.choose h2 else 0
    have hpickSD : ∀ O : Finset (Fin d → ℝ), O.Nonempty → pickSD O ∈ O := fun O hO => by
      unfold pickSD; by_cases h1 : ∃ x ∈ O, ∃ hx : x ∈ J, (⟨x, hx⟩ : J) ∈ SD
      · rw [dif_pos h1]; exact (Classical.choose_spec h1).1
      · rw [dif_neg h1, dif_pos hO]; exact Classical.choose_spec hO
    obtain ⟨OddCyc, mate, hOC, _, _, _, hinv, hfixOut, hadjM, _, hfixW⟩ :=
      fd_involution_matching hfd (fun _ => false) pickSD hpickSD
    have hmateJ_mem : ∀ x : J, mate x.1 ∈ J := fun x => by
      by_cases hxW : x.1 ∈ W
      · by_cases hfx : mate x.1 = x.1
        · rw [hfx]; exact x.2
        · rcases hadjM x.1 hfx with h1 | h2
          · exact hWJ (hfd.mem_right _ _ h1)
          · exact hWJ (hfd.mem_left _ _ h2)
      · rw [hfixOut x.1 hxW]; exact x.2
    let mateJ : J → J := fun x => ⟨mate x.1, hmateJ_mem x⟩
    have hbar := involution_matching_barrier J0 SD DJ hDJ_sub mateJ
      (fun x => Subtype.ext (hinv x.1))
      (fun x hxD => Subtype.ext (hfixOut x.1 fun h => (activeSet_mem_iff.mp h).2 ((hDSD_mem x).mpr hxD)))
      (fun x hne => by
        have hne1 : mate x.1 ≠ x.1 := fun h => hne (Subtype.ext h)
        have hH : (unblockedGraph K {q} J).Adj x (mateJ x) := by
          rcases hadjM x.1 hne1 with h1 | h2
          · exact hdg.2.2.2.2.2 t htF x.1 (mate x.1) h1
          · exact SimpleGraph.Adj.symm (G := unblockedGraph K {q} J) (hdg.2.2.2.2.2 t htF (mate x.1) x.1 h2)
        cases useLJ
        · exact hH
        · exact Or.inl ⟨hH.1, hH.2 q (Finset.mem_singleton_self q)⟩)
    let Starts := fdStarts W (shiftArrow K {q} J F t)
    let OddStarts := Starts.filter (fun s => Odd (fdPathLen hfd s))
    let ChgStarts := Starts.filter (fun s => ∃ e ∈ chargingArrows ρ, ρ.termS e = t ∧ e.2.2 = s)
    have hChg_card : ChgStarts.card = received ρ t := by
      symm; refine Finset.card_bij (fun e _ => e.2.2) ?_ ?_ ?_
      · intro e he; obtain ⟨heC, het⟩ := Finset.mem_filter.mp he
        have h2vt : isTwoVertexPath K {q} J F t e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h2vt.1.2.1, h2vt.2.1⟩, e, heC, het, rfl⟩
      · intro e₁ h1 e₂ h2 hbeq
        obtain ⟨h1C, h1t⟩ := Finset.mem_filter.mp h1; obtain ⟨h2C, h2t⟩ := Finset.mem_filter.mp h2
        obtain ⟨h1S, h12v⟩ := Finset.mem_filter.mp h1C; obtain ⟨h2S, h22v⟩ := Finset.mem_filter.mp h2C
        have haeq := hdg.2.2.2.2.1 t htF e₁.2.2 _ _ (h1t ▸ h12v).1 (hbeq ▸ (h2t ▸ h22v).1)
        exact ρ.charge_inj e₁ h1S e₂ h2S h12v h22v (h1t.trans h2t.symm) hbeq haeq
      · intro s hs; obtain ⟨_, e, heC, het, rfl⟩ := Finset.mem_filter.mp hs
        exact ⟨e, Finset.mem_filter.mpr ⟨heC, het⟩, rfl⟩
    have hOdd_disj_Chg : Disjoint OddStarts ChgStarts := by
      rw [Finset.disjoint_left]; intro s h1 h2
      obtain ⟨hsS, e, heC, het, rfl⟩ := Finset.mem_filter.mp h2
      have h2vt : isTwoVertexPath K {q} J F t e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
      have ⟨hsW, hst⟩ := Finset.mem_filter.mp hsS
      have h1w : fdWalk (shiftArrow K {q} J F t) e.2.2 1 = some e.2.1 := by simp [fdWalk, (fdNext_eq_some hfd).mpr h2vt.1]
      have h2w : fdWalk (shiftArrow K {q} J F t) e.2.2 2 = none := by
        change (fdWalk (shiftArrow K {q} J F t) e.2.2 1).bind (fdNext (shiftArrow K {q} J F t)) = none
        rw [h1w, Option.bind_some]; unfold fdNext; rw [dif_neg (by push_neg; exact h2vt.2.2)]
      have hlen2 : fdPathLen hfd e.2.2 = 2 := by
        unfold fdPathLen; rw [dif_pos ⟨hsW, hst⟩]
        apply le_antisymm (Nat.find_min' (fdWalk_terminates hfd hsW hst) h2w)
        by_contra hlt'; push_neg at hlt'
        have h0' := fdWalk_none_mono (show Nat.find (fdWalk_terminates hfd hsW hst) ≤ 1 by omega)
          (Nat.find_spec (fdWalk_terminates hfd hsW hst))
        rw [h0'] at h1w; exact absurd h1w (by simp)
      have hodd := (Finset.mem_filter.mp h1).2; rw [hlen2] at hodd
      exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ hodd
    have hStarts_card : Starts.card = numDirectedPaths K {q} J F t := by
      unfold numDirectedPaths; congr 1; ext x; constructor
      · intro h; have hm := Finset.mem_filter.mp h; exact Finset.mem_filter.mpr ⟨hm.1, hm.1, hm.2⟩
      · intro h; have hm := Finset.mem_filter.mp h; exact Finset.mem_filter.mpr ⟨hm.1, hm.2.2⟩
    have hOdd_le : OddStarts.card ≤ uncharged ρ t := by
      have hle := (Finset.card_union_of_disjoint hOdd_disj_Chg).symm ▸
        Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      rw [hStarts_card, hChg_card] at hle; unfold uncharged; omega
    let M0Set := OddCyc.filter (fun O => ∀ x ∈ O, ∀ hx : x ∈ J, (⟨x, hx⟩ : J) ∉ SD)
    let ExpOut := Finset.univ.filter (fun x : J => x ∉ SD ∧ mateJ x = x)
    have hExpOut_le : ExpOut.card ≤ OddStarts.card + M0Set.card := by
      let E1 := ExpOut.filter (fun x : J => ∃ s ∈ OddStarts, x.1 = s)
      let E2 := ExpOut.filter (fun x : J => ∃ O ∈ M0Set, x.1 = pickSD O)
      have hcov : ExpOut ⊆ E1 ∪ E2 := by
        intro x hx; obtain ⟨_, hxNSD, hfx⟩ := Finset.mem_filter.mp hx
        have hxW : x.1 ∈ W := activeSet_mem_iff.mpr ⟨x.2, fun h => hxNSD (hDJ_sub ((hDSD_mem x).mp h))⟩
        rcases (hfixW x.1 hxW).mp (congrArg Subtype.val hfx) with ⟨s, hs, hodd, heq⟩ | ⟨O, hO, heq⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, s, Finset.mem_filter.mpr ⟨hs, hodd⟩, by simpa using heq⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, O, Finset.mem_filter.mpr ⟨hO, ?_⟩, heq⟩)
          by_contra hmeet; push_neg at hmeet
          have hpk : (⟨pickSD O, hWJ ((hOC O hO).1 (hpickSD O (Finset.card_pos.mp (by have := (hOC O hO).2.2.1; omega))))⟩ : J) ∈ SD := by
            simp only [pickSD, dif_pos hmeet]; exact (Classical.choose_spec hmeet).2.choose_spec
          exact hxNSD (by convert hpk using 1; exact Subtype.ext heq)
      have hE1 : E1.card ≤ OddStarts.card := Finset.card_le_card_of_injOn Subtype.val
        (fun x hx => by obtain ⟨_, s, hs, rfl⟩ := Finset.mem_filter.mp hx; exact hs)
        (fun _ _ _ _ h => Subtype.ext h)
      have hE2 : E2.card ≤ M0Set.card := Finset.card_le_card_of_injOn
        (fun x => if h : ∃ O ∈ M0Set, x.1 = pickSD O then Classical.choose h else ∅)
        (fun x hx => by have h := (Finset.mem_filter.mp hx).2; simp only [dif_pos h]; exact (Classical.choose_spec h).1)
        (fun x₁ h1 x₂ h2 heq => by
          have he1 := (Finset.mem_filter.mp h1).2; have he2 := (Finset.mem_filter.mp h2).2
          simp only [dif_pos he1, dif_pos he2] at heq
          exact Subtype.ext ((Classical.choose_spec he1).2.trans ((congrArg pickSD heq).trans (Classical.choose_spec he2).2.symm)))
      exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hE1 hE2))
    have hSD_ge2 : 2 ≤ SD.card := hDJ_card ▸ Finset.card_le_card hDJ_sub
    have hbar1 : oddComponentsCount (J0.induce {w : J | w ∉ SD}) +
        (SD.filter (fun x : J => x ∉ DJ ∧ mateJ x = x)).card ≤ ExpOut.card + (SD.card - DJ.card) := hbar.1
    rw [hDJ_card] at hbar1
    have hM0_pos : 0 < M0Set.card := by omega
    obtain ⟨O, hOM0⟩ := Finset.card_pos.mp hM0_pos
    obtain ⟨hOW, hOodd, hOge3, fO, hfOinj, hfOO, hfOarr⟩ := hOC O (Finset.mem_filter.mp hOM0).1
    have h5 := (oddCyc_selected_card hs htF hDne (hdg.2.2.2.2.2 t htF)
      (hOW.trans hWJ) hOodd hOge3 hfOinj hfOO hfOarr).2
      (fun r hB => (Finset.mem_filter.mp hOM0).2 (fO r) (hfOO r) _ (Finset.mem_union_left _ (Finset.mem_union_left _ hB)))
    have hL5 : 5 ≤ ((selectedArrows K q J F B X).filter (fun e => e.1 = t)).card :=
      h5.trans (Finset.card_le_card (Finset.filter_subset _ _))
    omega
  have hsent0 : sent ρ t = 0 := by omega
  have hbud' : ((selectedArrows K q J F B X).filter (fun e => e.1 = t)).card + EB.card + 0 ≤
      sent ρ t + 2 * ((inactiveSet K {q} J t).card + uncharged ρ t) := hbud
  have hSt_EB_le8 : ((selectedArrows K q J F B X).filter (fun e => e.1 = t)).card + EB.card ≤ 8 := by omega
  refine ⟨hNi_le_EB, by change EB.card ≤ 4; omega, hD2, hunch2, hsent0, fun x hx => ⟨hEB_act x hx, hEB_start x hx⟩,
    hEB_notExt, hEB_notSupp, hSt_EB_le8⟩

end StrictnessHelpers

set_option maxHeartbeats 1200000 in
private theorem step3_patch_accounting (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {R : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hR : (R : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqR : q ∉ R)
    (hTF : IsTriangleFree (compatGraph K R))
    (hEven : Even R.card)
    (hOddL : 2 ≤ oddComponentsCount (supportedUnblockedGraph K q R))
    (hEdge : ∃ u v : R, (unblockedGraph K {q} R).Adj u v)
    (hConv : InConvexPosition (insert q R))
    (hND : NonDomination K (insert q R) R)
    (hs : IsSparseBarrier K q R true ∅ ∅) :
    PatchAccounting K R q R ∅ ∅ := by
  classical
  by_contra hnot
  have hQ : (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K := by simpa using hq
  have hdis : Disjoint ({q} : Finset (Fin d → ℝ)) R := by simp [hqR]
  have hND' := nd_union_singleton hND
  let H := unblockedGraph K {q} R
  let L := supportedUnblockedGraph K q R
  let degH : R → ℕ := fun v => (Finset.univ.filter (fun u : R => H.Adj v u)).card
  -- (1) Every nonisolated vertex `j` of `H` has `3 ≤ degH j`!
  have hdeg_ge3 : ∀ j : R, (∃ i : R, H.Adj i j) → 3 ≤ degH j := by
    intro j ⟨i, hij⟩
    obtain ⟨Ω, hP, _⟩ := lemma_exclusive_patch hd hK hQ hR hdis hTF hND' i.2 j.2 hij.1 hij.2 1 one_pos
    obtain ⟨F, hF, ρ, t, htF, htΩ, hno_exc, hg0⟩ := not_patch_accounting_witness hnot hP.1 hP.2.1 hP.2.2.1
    have hiW : i.1 ∈ activeSet K {q} R t := by
      by_contra hna; exact hno_exc i.1 i.2 ((patch_inactive_exclusive (Finset.Subset.refl R) i.2 j.2 hP htF htΩ).1 hna)
    have hjW : j.1 ∈ activeSet K {q} R t := by
      by_contra hna; exact hno_exc j.1 j.2 ((patch_inactive_exclusive (Finset.Subset.refl R) i.2 j.2 hP htF htΩ).2 hna)
    have hroles := patch_exclusions_roles hd hK hR hq hqR hTF (Finset.Subset.refl R) hF i.2 j.2 hij hP ρ htF htΩ hiW hjW
    have hjChg : ∃ e ∈ chargingArrows ρ, ρ.termS e = t ∧ e.2.2 = j.1 := by
      by_contra hUnch
      have h1 := two_uncharged_start_exclusion hd hK hR hq hqR hTF (Finset.Subset.refl R) hEven hF hs
        i.2 j.2 hij hP ρ htF htΩ hiW hjW hUnch
      omega
    obtain ⟨e, heC, het, hej⟩ := hjChg
    obtain ⟨hai, z, hzi, hza, hjz, _⟩ := hroles.2.2.2.2.2 e heC het hej
    have hdg := lemma_midpoint_digraph hd hK hQ hR hdis hTF hF
    have h2vt : isTwoVertexPath K {q} R F t j.1 e.2.1 := het ▸ hej ▸ (Finset.mem_filter.mp heC).2
    have haR : e.2.1 ∈ R := (activeSet_mem_iff.mp h2vt.1.1).1
    let a : R := ⟨e.2.1, haR⟩
    have hja : H.Adj j a := hdg.2.2.2.2.2 t htF j.1 a.1 h2vt.1
    have hsub : ({i, a, z} : Finset R) ⊆ Finset.univ.filter (fun u : R => H.Adj j u) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl
      · exact hij.symm
      · exact hja
      · exact hjz
    have hne1 : i ≠ a := fun h => hai (congrArg Subtype.val h.symm)
    have hne2 : i ≠ z := fun h => hzi (congrArg Subtype.val h.symm)
    have hne3 : a ≠ z := fun h => hza (congrArg Subtype.val h.symm)
    have hc3 : ({i, a, z} : Finset R).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
    exact hc3 ▸ Finset.card_le_card hsub
  -- (2) Every nonisolated vertex `i` has `degH i ≤ 4`, and if `degH i = 4` its `H`-component has EVEN card!
  have hdeg_le4_and_even : ∀ i : R, (∃ j : R, H.Adj i j) →
      degH i ≤ 4 ∧
      (degH i = 4 → Even (Finset.univ.filter (fun x : R => H.connectedComponentMk x = H.connectedComponentMk i)).card) := by
    intro i ⟨j0, hij0⟩
    have h3 : 3 ≤ degH i := hdeg_ge3 i ⟨j0, hij0.symm⟩
    obtain ⟨Ω, bad, ho, hsub, hne, _, hMulti⟩ := lemma_multi_neighbor_patch hd hK hQ hR hdis hTF hND' i.2 1 one_pos
    obtain ⟨F, hF, ρ, t, htF, htΩ, hno_exc, hg0⟩ := not_patch_accounting_witness hnot ho hsub hne
    have hm := multi_neighbor_deg_bound hd hK hR hq hqR hTF (Finset.Subset.refl R) hEven hF hs
      i.2 hMulti ρ htF htΩ hno_exc hg0 h3
    obtain ⟨hNi_le_EB, hEB_le4, hD2, hunch2, hsent0, hEB_act, hEB_notExt, hEB_notSupp, hSt_EB⟩ := hm
    let Ni := Finset.univ.filter (fun u : R => H.Adj i u)
    let GoodN := Ni.filter (fun u => ∀ b, bad = some b → u.1 ≠ b)
    let EB := insert i.1 (GoodN.image Subtype.val)
    have hNi_le_EB' : degH i ≤ EB.card := hNi_le_EB
    have hEB_le4' : EB.card ≤ 4 := hEB_le4
    have hSt_EB' : ((selectedArrows K q R F ∅ ∅).filter (fun e => e.1 = t)).card + EB.card ≤ 8 := hSt_EB
    refine ⟨by omega, fun hdeg4 => ?_⟩
    -- When `degH i = 4`, `EB.card = 4`, `St.card ≤ 4`, so `OddCyc = ∅` and all 4 unsuppressed start roles lie in `i`'s `H`-component!
    have hEB4 : EB.card = 4 := by omega
    let M : Finset R := Finset.univ.filter (fun x : R => H.connectedComponentMk x = H.connectedComponentMk i)
    have hEB_in_M : ∀ x ∈ EB, ∃ hx : x ∈ R, (⟨x, hx⟩ : R) ∈ M := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ⟨i.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx'
        have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
        exact ⟨u.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cc_adj hadj).symm⟩⟩
    have hdg := lemma_midpoint_digraph hd hK hQ hR hdis hTF hF
    let W := activeSet K {q} R t
    let D := inactiveSet K {q} R t
    have hD2' : D.card = 2 := hD2
    have hWR : W ⊆ R := fun x hx => (activeSet_mem_iff.mp hx).1
    have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
    have hfd : FuncDigraph W (shiftArrow K {q} R F t) :=
      ⟨fun _ _ h => h.2.1, fun _ _ h => h.1, fun _ h => h.2.2.1 rfl,
       hdg.2.2.2.1 t htF, hdg.2.2.2.2.1 t htF⟩
    -- Build `OddCyc, mate` on `W`
    let pick0 : Finset (Fin d → ℝ) → Fin d → ℝ := fun O => if h : O.Nonempty then Classical.choose h else 0
    obtain ⟨OddCyc, mate, hOC, _, _, _, hinv, hfixOut, hadjM, _, hfixW⟩ :=
      fd_involution_matching hfd (fun _ => false) pick0 (fun O hO => by simp only [pick0, dif_pos hO]; exact Classical.choose_spec hO)
    -- `OddCyc = ∅` because `B = ∅` so any `O ∈ OddCyc` gives `5 ≤ St.card`, contradicting `St.card + 4 ≤ 8`!
    have hOC_emp : OddCyc = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr; intro O hO
      obtain ⟨hOW, hOodd, hOge3, fO, hfOinj, hfOO, hfOarr⟩ := hOC O hO
      have h5 := (oddCyc_selected_card hs htF hDne (hdg.2.2.2.2.2 t htF)
        (hOW.trans hWR) hOodd hOge3 hfOinj hfOO hfOarr).2 (fun _ h => Finset.notMem_empty _ h)
      have hL5 : 5 ≤ ((selectedArrows K q R F ∅ ∅).filter (fun e => e.1 = t)).card :=
        h5.trans (Finset.card_le_card (Finset.filter_subset _ _))
      omega
    -- Every start role in `R1 \ SuppZ` belongs to `EB` (since `EB ⊆ R1 \ SuppZ`, `EB.card = 4`, `(R1 \ SuppZ).card = 4`!)
    let R1 : Finset (Fin d → ℝ) := D ∪ W.filter (fun x => isPathStart K {q} R F t x)
    let Arr := (chargingArrows ρ).filter (fun e => ρ.termS e = t)
    have hex_z : ∀ e ∈ Arr, ∃ z, z ≠ e.2.1 ∧ shiftArrow K {q} R F e.1 e.2.2 z := fun e he =>
      (selected_selectable e (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2.2.2
    let SuppZ : Finset (Fin d → ℝ) := Arr.image (fun e => if h : e ∈ Arr then Classical.choose (hex_z e h) else 0)
    have hSuppZ_card : SuppZ.card = received ρ t := by
      refine Finset.card_image_of_injOn fun e₁ h1 e₂ h2 heq => ?_
      have h1' : e₁ ∈ Arr := Finset.mem_coe.mp h1; have h2' : e₂ ∈ Arr := Finset.mem_coe.mp h2
      change (if h : e₁ ∈ Arr then Classical.choose (hex_z e₁ h) else 0) =
        (if h : e₂ ∈ Arr then Classical.choose (hex_z e₂ h) else 0) at heq
      rw [dif_pos h1', dif_pos h2'] at heq
      obtain ⟨h1C, h1t⟩ := Finset.mem_filter.mp h1'; obtain ⟨h2C, h2t⟩ := Finset.mem_filter.mp h2'
      obtain ⟨h1S, h12v⟩ := Finset.mem_filter.mp h1C; obtain ⟨h2S, h22v⟩ := Finset.mem_filter.mp h2C
      have hz1 := Classical.choose_spec (hex_z e₁ h1'); have hz2 := Classical.choose_spec (hex_z e₂ h2')
      exact (ρ.supp_disj_ext t htF).2 e₁ h1S e₂ h2S h1t h2t (h1t ▸ h12v) (h2t ▸ h22v)
        (Or.inr ⟨_, hz1.1, heq ▸ hz2.1, hz1.2, heq ▸ hz2.2⟩)
    have hR1_card : R1.card = 2 + numDirectedPaths K {q} R F t := by
      have hdis_DW : Disjoint D (W.filter (fun x => isPathStart K {q} R F t x)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; exact (activeSet_mem_iff.mp (Finset.mem_filter.mp hx2).1).2 hx1
      rw [Finset.card_union_of_disjoint hdis_DW, hD2]; rfl
    have hSuppZ_R1 : SuppZ ⊆ R1 := by
      intro z hz; obtain ⟨e, heA, rfl⟩ := Finset.mem_image.mp hz; simp only [dif_pos heA]
      obtain ⟨heC, het⟩ := Finset.mem_filter.mp heA; obtain ⟨heS, h2v⟩ := Finset.mem_filter.mp heC
      have hsp := Classical.choose_spec (hex_z e heA)
      have hr := ((ρ.supp_spec e heS h2v).2 _ hsp.1 hsp.2).1; rw [het] at hr
      rcases hr.2 with hD | hSt
      · exact Finset.mem_union_left _ hD
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hSt.1, hSt⟩)
    have hEB_sub_sdiff : EB ⊆ R1 \ SuppZ := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(hEB_act x hx).1, (hEB_act x hx).2⟩), ?_⟩
      intro hz; obtain ⟨e, heA, hzeq⟩ := Finset.mem_image.mp hz; simp only [dif_pos heA] at hzeq
      obtain ⟨heC, het⟩ := Finset.mem_filter.mp heA; have hsp := Classical.choose_spec (hex_z e heA)
      exact hEB_notSupp e heC het x (hzeq ▸ hsp.1) (hzeq ▸ hsp.2) hx
    have hrec_le := received_le_paths ρ (hdg.2.2.2.2.1 t htF)
    have hR1_sdiff_eq : R1 \ SuppZ = EB := by
      refine (Finset.eq_of_subset_of_card_le hEB_sub_sdiff ?_).symm
      rw [Finset.card_sdiff_of_subset hSuppZ_R1, hR1_card, hSuppZ_card, hEB4]
      unfold uncharged at hunch2; omega
    -- Wait: EVERY element of `R1` outside `M` is in `SuppZ`, AND every `e ∈ Arr` with `e.2.2 ∉ M`
    -- has its suppressed start `z` OUTSIDE `M` (since `H.Adj e.2.2 z`), AND every `e ∈ Arr` with `e.2.2 ∈ M`
    -- has `z ∈ M`! So `R1 ∩ M` and `SuppZ ∩ M` differ by `EB`, while `R1 \ M = SuppZ \ M`!
    -- Therefore: `#(D ∩ M) + #(uncharged paths in M) = 4`, so `D ⊆ M` and ALL uncharged paths lie in `M`!
    have hAll_in_M : ∀ x ∈ R1, (∃ hx : x ∈ R, (⟨x, hx⟩ : R) ∉ M) → x ∈ SuppZ := by
      intro x hx ⟨hxR, hxNM⟩
      by_contra hxNS
      have hxEB : x ∈ EB := hR1_sdiff_eq ▸ Finset.mem_sdiff.mpr ⟨hx, hxNS⟩
      obtain ⟨hxR', hxM⟩ := hEB_in_M x hxEB
      exact hxNM (by convert hxM)
    -- Count `R1_out := R1.filter (∉ M)` vs `SuppZ_out := SuppZ.filter (∉ M)` vs `Chg_out`!
    let Mval : Finset (Fin d → ℝ) := M.image Subtype.val
    have hMval_iff : ∀ x : R, x.1 ∈ Mval ↔ x ∈ M := fun x => by
      simp [Mval]
    have hChg_same_M : ∀ e ∈ Arr, e.2.2 ∈ Mval ↔
        (if h : e ∈ Arr then Classical.choose (hex_z e h) else 0) ∈ Mval := by
      intro e heA; simp only [dif_pos heA]
      obtain ⟨heC, het⟩ := Finset.mem_filter.mp heA
      obtain ⟨heS, _⟩ := Finset.mem_filter.mp heC
      have he1F : e.1 ∈ F := (Finset.mem_product.mp (Finset.mem_filter.mp heS).1).1
      have hsp := Classical.choose_spec (hex_z e heA)
      have hbR : e.2.2 ∈ R := (activeSet_mem_iff.mp hsp.2.2.1).1
      have hzR : Classical.choose (hex_z e heA) ∈ R := (activeSet_mem_iff.mp hsp.2.1).1
      have hadj : H.Adj ⟨e.2.2, hbR⟩ ⟨Classical.choose (hex_z e heA), hzR⟩ := hdg.2.2.2.2.2 e.1 he1F _ _ hsp.2
      rw [hMval_iff ⟨e.2.2, hbR⟩, hMval_iff ⟨Classical.choose (hex_z e heA), hzR⟩]
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, cc_adj hadj]
    let Starts := fdStarts W (shiftArrow K {q} R F t)
    let ChgStarts := Starts.filter (fun s => ∃ e ∈ chargingArrows ρ, ρ.termS e = t ∧ e.2.2 = s)
    let R1_out := R1.filter (fun x => x ∉ Mval)
    let SuppZ_out := SuppZ.filter (fun x => x ∉ Mval)
    let Chg_out := ChgStarts.filter (fun x => x ∉ Mval)
    have hR1out_sub : R1_out ⊆ SuppZ_out := by
      intro x hx; obtain ⟨hxR1, hxNM⟩ := Finset.mem_filter.mp hx
      have hxR : x ∈ R := by
        rcases Finset.mem_union.mp hxR1 with hD | hS
        · exact (inactive_light hD).1
        · exact hWR (Finset.mem_filter.mp hS).1
      exact Finset.mem_filter.mpr ⟨hAll_in_M x hxR1 ⟨hxR, fun h => hxNM (Finset.mem_image_of_mem _ h)⟩, hxNM⟩
    have hSuppOut_eq_ChgOut : SuppZ_out.card = Chg_out.card := by
      have h1 : SuppZ_out.card = (Arr.filter (fun e => e.2.2 ∉ Mval)).card := by
        symm; refine Finset.card_bij (fun e _ => if h : e ∈ Arr then Classical.choose (hex_z e h) else 0) ?_ ?_ ?_
        · intro e he; obtain ⟨heA, heNM⟩ := Finset.mem_filter.mp he
          refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ heA, ?_⟩
          exact fun h => heNM ((hChg_same_M e heA).mpr h)
        · intro e₁ h1 e₂ h2 heq
          have h1A := (Finset.mem_filter.mp h1).1; have h2A := (Finset.mem_filter.mp h2).1
          simp only [dif_pos h1A, dif_pos h2A] at heq
          obtain ⟨h1C, h1t⟩ := Finset.mem_filter.mp h1A; obtain ⟨h2C, h2t⟩ := Finset.mem_filter.mp h2A
          obtain ⟨h1S, h12v⟩ := Finset.mem_filter.mp h1C; obtain ⟨h2S, h22v⟩ := Finset.mem_filter.mp h2C
          have hz1 := Classical.choose_spec (hex_z e₁ h1A); have hz2 := Classical.choose_spec (hex_z e₂ h2A)
          exact (ρ.supp_disj_ext t htF).2 e₁ h1S e₂ h2S h1t h2t (h1t ▸ h12v) (h2t ▸ h22v)
            (Or.inr ⟨_, hz1.1, heq ▸ hz2.1, hz1.2, heq ▸ hz2.2⟩)
        · intro z hz; obtain ⟨hzS, hzNM⟩ := Finset.mem_filter.mp hz
          obtain ⟨e, heA, rfl⟩ := Finset.mem_image.mp hzS
          exact ⟨e, Finset.mem_filter.mpr ⟨heA, fun h => hzNM ((hChg_same_M e heA).mp h)⟩, rfl⟩
      have h2 : Chg_out.card = (Arr.filter (fun e => e.2.2 ∉ Mval)).card := by
        symm; refine Finset.card_bij (fun e _ => e.2.2) ?_ ?_ ?_
        · intro e he; obtain ⟨heA, heNM⟩ := Finset.mem_filter.mp he
          obtain ⟨heC, het⟩ := Finset.mem_filter.mp heA
          have h2vt : isTwoVertexPath K {q} R F t e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h2vt.1.2.1, h2vt.2.1⟩, e, heC, het, rfl⟩, heNM⟩
        · intro e₁ h1 e₂ h2 hbeq
          obtain ⟨h1C, h1t⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
          obtain ⟨h2C, h2t⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h2).1
          obtain ⟨h1S, h12v⟩ := Finset.mem_filter.mp h1C; obtain ⟨h2S, h22v⟩ := Finset.mem_filter.mp h2C
          have haeq := hdg.2.2.2.2.1 t htF e₁.2.2 _ _ (h1t ▸ h12v).1 (hbeq ▸ (h2t ▸ h22v).1)
          exact ρ.charge_inj e₁ h1S e₂ h2S h12v h22v (h1t.trans h2t.symm) hbeq haeq
        · intro s hs; obtain ⟨hsC, hsNM⟩ := Finset.mem_filter.mp hs
          obtain ⟨_, e, heC, het, rfl⟩ := Finset.mem_filter.mp hsC
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heC, het⟩, hsNM⟩, rfl⟩
      omega
    have hChgOut_sub_R1Out : Chg_out ⊆ R1_out := fun s hs => by
      obtain ⟨hsC, hsNM⟩ := Finset.mem_filter.mp hs
      have hsS := (Finset.mem_filter.mp hsC).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hsS).1, (Finset.mem_filter.mp hsS).1, (Finset.mem_filter.mp hsS).2⟩), hsNM⟩
    have hR1Out_eq_ChgOut : R1_out = Chg_out :=
      Finset.eq_of_subset_of_card_le hChgOut_sub_R1Out (by have := Finset.card_le_card hR1out_sub; omega) |>.symm
    -- Hence `D ⊆ Mval` AND every `s ∈ OddStarts` is in `Mval`!
    have hD_sub_M : D ⊆ Mval := by
      intro x hxD; by_contra hxNM
      have hxC : x ∈ Chg_out := hR1Out_eq_ChgOut ▸ Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hxD, hxNM⟩
      exact (activeSet_mem_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxC).1).1).1).2 hxD
    -- Look at `mate` restricted to `Mval \ D`!
    -- Wait: `mate` maps `Mval` to `Mval` (since `mate x ≠ x` is an `H`-edge!) and its fixed points in `Mval \ D`
    -- are `OddStarts ∩ Mval`! Wait: EVERY `s ∈ OddStarts` is in `Mval` (since `OddStarts` is disjoint from `ChgStarts`!),
    -- AND `OddStarts.card = 2` (by `involution_matching_barrier` with `OddCyc = ∅`!)!
    let OddStarts := Starts.filter (fun s => Odd (fdPathLen hfd s))
    have hOdd_sub_M : OddStarts ⊆ Mval := by
      intro s hsO; by_contra hsNM
      have hsS := (Finset.mem_filter.mp hsO).1
      have hsR1 : s ∈ R1_out := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hsS).1, (Finset.mem_filter.mp hsS).1, (Finset.mem_filter.mp hsS).2⟩), hsNM⟩
      have hsC := (Finset.mem_filter.mp (hR1Out_eq_ChgOut ▸ hsR1)).1
      obtain ⟨_, e, heC, het, rfl⟩ := Finset.mem_filter.mp hsC
      have h2vt : isTwoVertexPath K {q} R F t e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
      have ⟨hsW, hst⟩ := Finset.mem_filter.mp hsS
      have h1w : fdWalk (shiftArrow K {q} R F t) e.2.2 1 = some e.2.1 := by simp [fdWalk, (fdNext_eq_some hfd).mpr h2vt.1]
      have h2w : fdWalk (shiftArrow K {q} R F t) e.2.2 2 = none := by
        change (fdWalk (shiftArrow K {q} R F t) e.2.2 1).bind (fdNext (shiftArrow K {q} R F t)) = none
        rw [h1w, Option.bind_some]; unfold fdNext; rw [dif_neg (by push_neg; exact h2vt.2.2)]
      have hlen2 : fdPathLen hfd e.2.2 = 2 := by
        unfold fdPathLen; rw [dif_pos ⟨hsW, hst⟩]
        apply le_antisymm (Nat.find_min' (fdWalk_terminates hfd hsW hst) h2w)
        by_contra hlt'; push_neg at hlt'
        have h0' := fdWalk_none_mono (show Nat.find (fdWalk_terminates hfd hsW hst) ≤ 1 by omega)
          (Nat.find_spec (fdWalk_terminates hfd hsW hst))
        rw [h0'] at h1w; exact absurd h1w (by simp)
      have hodd := (Finset.mem_filter.mp hsO).2; rw [hlen2] at hodd
      exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ hodd
    -- Also `OddStarts.card = 2`: `OddStarts.card ≤ uncharged = 2`, and `involution_matching_barrier` with `SD = DJ`, `OddCyc = ∅` gives `2 ≤ OddStarts.card`!
    have hOdd2 : OddStarts.card = 2 := by
      have hChg_card : ChgStarts.card = received ρ t := by
        symm; refine Finset.card_bij (fun e _ => e.2.2) ?_ ?_ ?_
        · intro e he; obtain ⟨heC, het⟩ := Finset.mem_filter.mp he
          have h2vt : isTwoVertexPath K {q} R F t e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h2vt.1.2.1, h2vt.2.1⟩, e, heC, het, rfl⟩
        · intro e₁ h1 e₂ h2 hbeq
          obtain ⟨h1C, h1t⟩ := Finset.mem_filter.mp h1; obtain ⟨h2C, h2t⟩ := Finset.mem_filter.mp h2
          obtain ⟨h1S, h12v⟩ := Finset.mem_filter.mp h1C; obtain ⟨h2S, h22v⟩ := Finset.mem_filter.mp h2C
          have haeq := hdg.2.2.2.2.1 t htF e₁.2.2 _ _ (h1t ▸ h12v).1 (hbeq ▸ (h2t ▸ h22v).1)
          exact ρ.charge_inj e₁ h1S e₂ h2S h12v h22v (h1t.trans h2t.symm) hbeq haeq
        · intro s hs; obtain ⟨_, e, heC, het, rfl⟩ := Finset.mem_filter.mp hs
          exact ⟨e, Finset.mem_filter.mpr ⟨heC, het⟩, rfl⟩
      have hOdd_disj_Chg : Disjoint OddStarts ChgStarts := by
        rw [Finset.disjoint_left]; intro s h1 h2
        obtain ⟨hsS, e, heC, het, rfl⟩ := Finset.mem_filter.mp h2
        have h2vt : isTwoVertexPath K {q} R F t e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
        have ⟨hsW, hst⟩ := Finset.mem_filter.mp hsS
        have h1w : fdWalk (shiftArrow K {q} R F t) e.2.2 1 = some e.2.1 := by simp [fdWalk, (fdNext_eq_some hfd).mpr h2vt.1]
        have h2w : fdWalk (shiftArrow K {q} R F t) e.2.2 2 = none := by
          change (fdWalk (shiftArrow K {q} R F t) e.2.2 1).bind (fdNext (shiftArrow K {q} R F t)) = none
          rw [h1w, Option.bind_some]; unfold fdNext; rw [dif_neg (by push_neg; exact h2vt.2.2)]
        have hlen2 : fdPathLen hfd e.2.2 = 2 := by
          unfold fdPathLen; rw [dif_pos ⟨hsW, hst⟩]
          apply le_antisymm (Nat.find_min' (fdWalk_terminates hfd hsW hst) h2w)
          by_contra hlt'; push_neg at hlt'
          have h0' := fdWalk_none_mono (show Nat.find (fdWalk_terminates hfd hsW hst) ≤ 1 by omega)
            (Nat.find_spec (fdWalk_terminates hfd hsW hst))
          rw [h0'] at h1w; exact absurd h1w (by simp)
        have hodd := (Finset.mem_filter.mp h1).2; rw [hlen2] at hodd
        exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ hodd
      have hStarts_card : Starts.card = numDirectedPaths K {q} R F t := by
        unfold numDirectedPaths; congr 1; ext x; constructor
        · intro h; have hm := Finset.mem_filter.mp h; exact Finset.mem_filter.mpr ⟨hm.1, hm.1, hm.2⟩
        · intro h; have hm := Finset.mem_filter.mp h; exact Finset.mem_filter.mpr ⟨hm.1, hm.2.2⟩
      have hle2 : OddStarts.card ≤ 2 := by
        have hle := (Finset.card_union_of_disjoint hOdd_disj_Chg).symm ▸
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        rw [hStarts_card, hChg_card] at hle; unfold uncharged at hunch2; omega
      obtain ⟨u, v, huv, hDuv⟩ := Finset.card_eq_two.mp hD2'
      have huD : u ∈ D := hDuv ▸ Finset.mem_insert_self u {v}
      have hvD : v ∈ D := hDuv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      have huR : u ∈ R := (inactive_light huD).1; have hvR : v ∈ R := (inactive_light hvD).1
      obtain ⟨XD, hXDX, hSD_bound⟩ := hs.2.1 ⟨u, huR⟩ ⟨v, hvR⟩ (inactive_supported_pair hq (hF htF) huD hvD huv)
      have hXD_emp : XD = ∅ := Finset.subset_empty.mp hXDX
      let DJ : Finset R := {⟨u, huR⟩, ⟨v, hvR⟩}
      have hDJ_card : DJ.card = 2 := Finset.card_pair (fun h => huv (congrArg Subtype.val h))
      have hDSD_mem : ∀ x : R, x.1 ∈ D ↔ x ∈ DJ := fun x => by
        simp only [DJ, hDuv, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.imp Subtype.ext Subtype.ext, fun h => h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
      have hDJ_le_odd : 2 ≤ oddComponentsCount (L.induce {w : R | w ∉ DJ}) := by
        dsimp only at hSD_bound; rw [hXD_emp] at hSD_bound
        rw [← hDJ_card]; convert hSD_bound using 1
        · congr 1; ext x; simp [DJ, Finset.mem_insert, Finset.mem_singleton]
        · exact oddComponentsCount_induce_congr (by ext x; simp [DJ, Finset.mem_insert, Finset.mem_singleton])
      have hmateJ_mem : ∀ x : R, mate x.1 ∈ R := fun x => by
        by_cases hxW : x.1 ∈ W
        · by_cases hfx : mate x.1 = x.1
          · rw [hfx]; exact x.2
          · rcases hadjM x.1 hfx with h1 | h2
            · exact hWR (hfd.mem_right _ _ h1)
            · exact hWR (hfd.mem_left _ _ h2)
        · rw [hfixOut x.1 hxW]; exact x.2
      let mateJ : R → R := fun x => ⟨mate x.1, hmateJ_mem x⟩
      have hbar := involution_matching_barrier L DJ DJ (Finset.Subset.refl _) mateJ
        (fun x => Subtype.ext (hinv x.1))
        (fun x hxD => Subtype.ext (hfixOut x.1 fun h => (activeSet_mem_iff.mp h).2 ((hDSD_mem x).mpr hxD)))
        (fun x hne => by
          have hne1 : mate x.1 ≠ x.1 := fun h => hne (Subtype.ext h)
          have hH : H.Adj x (mateJ x) := by
            rcases hadjM x.1 hne1 with h1 | h2
            · exact hdg.2.2.2.2.2 t htF x.1 (mate x.1) h1
            · exact SimpleGraph.Adj.symm (G := H) (hdg.2.2.2.2.2 t htF (mate x.1) x.1 h2)
          exact Or.inl ⟨hH.1, hH.2 q (Finset.mem_singleton_self q)⟩)
      have hExp_le : (Finset.univ.filter (fun x : R => x ∉ DJ ∧ mateJ x = x)).card ≤ OddStarts.card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
        intro x hx; obtain ⟨_, hxND, hfx⟩ := Finset.mem_filter.mp hx
        have hxW : x.1 ∈ W := activeSet_mem_iff.mpr ⟨x.2, fun h => hxND ((hDSD_mem x).mp h)⟩
        rcases (hfixW x.1 hxW).mp (congrArg Subtype.val hfx) with ⟨s, hs, hodd, heq⟩ | ⟨O, hO, _⟩
        · exact (by simpa using heq : x.1 = s) ▸ Finset.mem_filter.mpr ⟨hs, hodd⟩
        · rw [hOC_emp] at hO; exact False.elim (Finset.notMem_empty _ hO)
      have h1 := hbar.1; omega
    -- Now `Mval \ (D ∪ OddStarts)` is paired off by `mate` without fixed points, so `Even M.card`!
    let Rem := Mval \ (D ∪ OddStarts)
    have hD_disj_Odd : Disjoint D OddStarts := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (activeSet_mem_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).1).2 hx1
    have hDU_sub : D ∪ OddStarts ⊆ Mval := Finset.union_subset hD_sub_M hOdd_sub_M
    have hRem_closed : ∀ x ∈ Rem, mate x ∈ Rem ∧ mate x ≠ x := by
      intro x hx
      obtain ⟨hxM, hxNDU⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨xR, hxRM, rfl⟩ := Finset.mem_image.mp hxM
      have hxND : xR.1 ∉ D := fun h => hxNDU (Finset.mem_union_left _ h)
      have hxNO : xR.1 ∉ OddStarts := fun h => hxNDU (Finset.mem_union_right _ h)
      have hxW : xR.1 ∈ W := activeSet_mem_iff.mpr ⟨xR.2, hxND⟩
      have hne : mate xR.1 ≠ xR.1 := by
        intro hfx
        rcases (hfixW xR.1 hxW).mp hfx with ⟨s, hs, hodd, heq⟩ | ⟨O, hO, _⟩
        · exact hxNO ((by simpa using heq : xR.1 = s) ▸ Finset.mem_filter.mpr ⟨hs, hodd⟩)
        · rw [hOC_emp] at hO; exact Finset.notMem_empty _ hO
      have hmW : mate xR.1 ∈ W := by
        rcases hadjM xR.1 hne with h1 | h2
        · exact hfd.mem_right _ _ h1
        · exact hfd.mem_left _ _ h2
      have hmR : mate xR.1 ∈ R := hWR hmW
      have hadj : H.Adj xR ⟨mate xR.1, hmR⟩ := by
        rcases hadjM xR.1 hne with h1 | h2
        · exact hdg.2.2.2.2.2 t htF _ _ h1
        · exact SimpleGraph.Adj.symm (G := H) (hdg.2.2.2.2.2 t htF _ _ h2)
      have hmM : (⟨mate xR.1, hmR⟩ : R) ∈ M :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cc_adj hadj).symm.trans (Finset.mem_filter.mp hxRM).2⟩
      have hmNDU : mate xR.1 ∉ D ∪ OddStarts := by
        intro h; rcases Finset.mem_union.mp h with hD | hO
        · exact (activeSet_mem_iff.mp hmW).2 hD
        · have hfx : mate (mate xR.1) = mate xR.1 :=
            (hfixW (mate xR.1) hmW).mpr (Or.inl ⟨mate xR.1, (Finset.mem_filter.mp hO).1, (Finset.mem_filter.mp hO).2, rfl⟩)
          rw [hinv xR.1] at hfx; exact hne hfx.symm
      exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hmM, hmNDU⟩, hne⟩
    have hRem_even : Even Rem.card := by
      let P : Finset (Sym2 (Fin d → ℝ)) := Rem.image (fun x => s(x, mate x))
      have h2P : 2 * P.card = Rem.card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun x => s(x, mate x)) (s := Rem) (t := P)
          (fun x hx => Finset.mem_image_of_mem _ hx)]
        have h2 : ∀ e ∈ P, (Rem.filter (fun x => s(x, mate x) = e)).card = 2 := by
          intro e he; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
          have hset : Rem.filter (fun x => s(x, mate x) = s(u, mate u)) = {u, mate u} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨_, heq⟩; exact Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left x (mate x))
            · rintro (rfl | rfl)
              · exact ⟨hu, rfl⟩
              · exact ⟨(hRem_closed u hu).1, by rw [hinv u, Sym2.eq_swap]⟩
          rw [hset, Finset.card_pair (hRem_closed u hu).2.symm]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
      exact ⟨P.card, by omega⟩
    have hMval_card : Mval.card = M.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hsd := Finset.card_sdiff_add_card_eq_card hDU_sub
    rw [Finset.card_union_of_disjoint hD_disj_Odd, hD2', hOdd2, hMval_card] at hsd
    change Rem.card + (2 + 2) = M.card at hsd
    rcases hRem_even with ⟨m, hm⟩
    exact ⟨m + 2, by change M.card = (m + 2) + (m + 2); omega⟩
  -- (3) Every nontrivial `H`-component `M` has EVEN cardinality (handshaking lemma!)
  have hnontriv_even : ∀ c : H.ConnectedComponent,
      2 ≤ (Finset.univ.filter (fun x : R => H.connectedComponentMk x = c)).card →
      Even (Finset.univ.filter (fun x : R => H.connectedComponentMk x = c)).card := by
    intro c hge2
    let M := Finset.univ.filter (fun x : R => H.connectedComponentMk x = c)
    have hge2' : 2 ≤ M.card := hge2
    by_contra hnotEven
    have hM_odd : Odd M.card := Nat.not_even_iff_odd.mp hnotEven
    -- Every `x ∈ M` is nonisolated (since `M.card ≥ 2`), so `degH x ∈ {3, 4}`, and by (2) `degH x ≠ 4`, so `degH x = 3`!
    have hdeg3_all : ∀ x ∈ M, degH x = 3 := by
      intro x hx
      have hne1 : ∃ y ∈ M, y ≠ x := by
        by_contra hall; push_neg at hall
        have hsub : M ⊆ {x} := fun y hy => Finset.mem_singleton.mpr (hall y hy)
        have := Finset.card_le_card hsub; simp at this; omega
      obtain ⟨y, hy, hyx⟩ := hne1
      have hreach : H.Reachable x y := SimpleGraph.ConnectedComponent.exact
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
      obtain ⟨p⟩ := hreach
      have hnoniso : ∃ z : R, H.Adj x z := by
        cases p with
        | nil => exact False.elim (hyx rfl)
        | cons hadj _ => exact ⟨_, hadj⟩
      have h3 := hdeg_ge3 x (by obtain ⟨z, hz⟩ := hnoniso; exact ⟨z, hz.symm⟩)
      have ⟨h4, hev4⟩ := hdeg_le4_and_even x hnoniso
      have hne4 : degH x ≠ 4 := fun h => hnotEven (by
        have hcx : H.connectedComponentMk x = c := (Finset.mem_filter.mp hx).2
        simpa [M, hcx] using hev4 h)
      omega
    -- Handshaking lemma on `M`: `∑ x ∈ M, degH x = 2 * |{(u, v) ∈ M × M : H.Adj u v}| / 2` is EVEN!
    have hsum_even : Even (∑ x ∈ M, degH x) := by
      let DirE := (M ×ˢ M).filter (fun p => H.Adj p.1 p.2)
      have hsum_eq : ∑ x ∈ M, degH x = DirE.card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := DirE) (t := M)
          (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
        refine Finset.sum_congr rfl fun x hx => ?_
        refine Finset.card_bij (fun u _ => (x, u)) ?_ ?_ ?_
        · intro u hu; have hadj := (Finset.mem_filter.mp hu).2
          have huM : u ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cc_adj hadj).symm.trans (Finset.mem_filter.mp hx).2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, huM⟩, hadj⟩, rfl⟩
        · intro _ _ _ _ h; exact congrArg Prod.snd h
        · intro p hp; obtain ⟨hpD, rfl⟩ := Finset.mem_filter.mp hp
          exact ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpD).2⟩, rfl⟩
      rw [hsum_eq]
      let UndirE := DirE.image (fun p => s(p.1, p.2))
      have h2U : 2 * UndirE.card = DirE.card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun p => s(p.1, p.2)) (s := DirE) (t := UndirE)
          (fun p hp => Finset.mem_image_of_mem _ hp)]
        have h2 : ∀ e ∈ UndirE, (DirE.filter (fun p => s(p.1, p.2) = e)).card = 2 := by
          intro e he; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
          obtain ⟨hpM, hadj⟩ := Finset.mem_filter.mp hp
          obtain ⟨h1M, h2M⟩ := Finset.mem_product.mp hpM
          have hne : p.1 ≠ p.2 := H.ne_of_adj hadj
          have hset : DirE.filter (fun q => s(q.1, q.2) = s(p.1, p.2)) = {(p.1, p.2), (p.2, p.1)} := by
            ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨_, heq⟩
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl (Prod.ext h1 h2)
              · exact Or.inr (Prod.ext h1 h2)
            · rintro (rfl | rfl)
              · exact ⟨hp, rfl⟩
              · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2M, h1M⟩, hadj.symm⟩, Sym2.eq_swap⟩
          rw [hset, Finset.card_pair (fun h => hne (congrArg Prod.fst h))]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
      exact ⟨UndirE.card, by omega⟩
    have hsum3 : ∑ x ∈ M, degH x = 3 * M.card := by
      rw [Finset.sum_congr rfl hdeg3_all, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum3] at hsum_even
    rcases hM_odd with ⟨m, hm⟩; rcases hsum_even with ⟨k, hk⟩; omega
  -- (4) Every odd component of `L` contains an isolated vertex of `H`!
  have hHL : ∀ u v : R, H.Adj u v → L.Adj u v := fun u v h => Or.inl ⟨h.1, h.2 q (Finset.mem_singleton_self q)⟩
  letI := ccFintype L
  letI := ccFintype H
  have hOddL_iso : ∀ cL : L.ConnectedComponent, Odd cL.supp.ncard →
      ∃ w : R, L.connectedComponentMk w = cL ∧ ∀ u : R, ¬ H.Adj w u := by
    intro cL hoddL
    let VL := Finset.univ.filter (fun x : R => L.connectedComponentMk x = cL)
    have hVL_odd : Odd VL.card := by
      have : cL.supp.ncard = VL.card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [VL, SimpleGraph.ConnectedComponent.mem_supp_iff]
      rwa [← this]
    let HComps := VL.image H.connectedComponentMk
    have hpart : VL.card = ∑ cH ∈ HComps, (Finset.univ.filter (fun x : R => H.connectedComponentMk x = cH)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := H.connectedComponentMk) (s := VL) (t := HComps)
        (fun x hx => Finset.mem_image_of_mem _ hx)]
      refine Finset.sum_congr rfl fun cH hcH => ?_
      congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, VL]
      constructor
      · exact fun h => h.2
      · intro hxH; refine ⟨?_, hxH⟩
        obtain ⟨y, hyVL, hyH⟩ := Finset.mem_image.mp hcH
        have hreachH : H.Reachable x y := SimpleGraph.ConnectedComponent.exact (hxH.trans hyH.symm)
        have hreachL : L.Reachable x y := hreachH.map ⟨id, fun {a b} h => hHL a b h⟩
        exact (SimpleGraph.ConnectedComponent.eq.mpr hreachL).trans (Finset.mem_filter.mp hyVL).2
    have hex_odd_cH : ∃ cH ∈ HComps, Odd (Finset.univ.filter (fun x : R => H.connectedComponentMk x = cH)).card := by
      by_contra hall; push_neg at hall
      have hev_sum : ∀ (S : Finset H.ConnectedComponent),
          (∀ cH ∈ S, Even (Finset.univ.filter (fun x : R => H.connectedComponentMk x = cH)).card) →
          Even (∑ cH ∈ S, (Finset.univ.filter (fun x : R => H.connectedComponentMk x = cH)).card) := by
        intro S; induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro h; rw [Finset.sum_insert ha]
          exact (h a (Finset.mem_insert_self _ _)).add (ih (fun c hc => h c (Finset.mem_insert_of_mem hc)))
      have hev := hev_sum HComps hall
      rw [← hpart] at hev
      exact Nat.not_even_iff_odd.mpr hVL_odd hev
    obtain ⟨cH, hcH, hcH_odd⟩ := hex_odd_cH
    have hcH_lt2 : (Finset.univ.filter (fun x : R => H.connectedComponentMk x = cH)).card < 2 := by
      by_contra hge2; push_neg at hge2
      exact Nat.not_even_iff_odd.mpr hcH_odd (hnontriv_even cH hge2)
    obtain ⟨w, hwVL, hwH⟩ := Finset.mem_image.mp hcH
    refine ⟨w, (Finset.mem_filter.mp hwVL).2, fun u hwu => ?_⟩
    have hne : w ≠ u := H.ne_of_adj hwu
    have huH : H.connectedComponentMk u = cH := (cc_adj hwu).symm.trans hwH
    have h2 : 2 ≤ (Finset.univ.filter (fun x : R => H.connectedComponentMk x = cH)).card := by
      rw [← Finset.card_pair hne]
      exact Finset.card_le_card (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwH⟩,
         Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huH⟩)⟩)
    omega
  -- (5) Two odd components of `L` give two distinct `H`-isolates `w₁, w₂`, consuming 2 of the 4 start slots!
  let OddLComps := Finset.univ.filter (fun cL : L.ConnectedComponent => Odd cL.supp.ncard)
  have hOddL2 : 2 ≤ OddLComps.card := by
    have hEq : oddComponentsCount L = OddLComps.card := by
      unfold oddComponentsCount; rw [← Set.ncard_coe_finset]; congr 1; ext c; simp [OddLComps]
    have hOddL' : 2 ≤ oddComponentsCount L := hOddL
    omega
  obtain ⟨cL₁, hc1, cL₂, hc2, hc12⟩ := Finset.one_lt_card.mp (by omega : 1 < OddLComps.card)
  obtain ⟨w₁, hw1L, hw1_iso⟩ := hOddL_iso cL₁ (Finset.mem_filter.mp hc1).2
  obtain ⟨w₂, hw2L, hw2_iso⟩ := hOddL_iso cL₂ (Finset.mem_filter.mp hc2).2
  have hw12 : w₁ ≠ w₂ := fun h => hc12 (hw1L.symm.trans ((congrArg L.connectedComponentMk h).trans hw2L))
  -- Pick a nonisolated vertex `i` from `hEdge`, take multi-neighbor patch near `i`, and get `5 ≤ 4`!
  obtain ⟨i, j0, hij0⟩ := hEdge
  have h3 : 3 ≤ degH i := hdeg_ge3 i ⟨j0, hij0.symm⟩
  obtain ⟨Ω, bad, ho, hsub, hne, _, hMulti⟩ := lemma_multi_neighbor_patch hd hK hQ hR hdis hTF hND' i.2 1 one_pos
  obtain ⟨F, hF, ρ, t, htF, htΩ, hno_exc, hg0⟩ := not_patch_accounting_witness hnot ho hsub hne
  have hm := multi_neighbor_deg_bound hd hK hR hq hqR hTF (Finset.Subset.refl R) hEven hF hs
    i.2 hMulti ρ htF htΩ hno_exc hg0 h3
  obtain ⟨hNi_le_EB, _, hD2, hunch2, _, hEB_act, _, hEB_notSupp, _⟩ := hm
  let Ni := Finset.univ.filter (fun u : R => H.Adj i u)
  let GoodN := Ni.filter (fun u => ∀ b, bad = some b → u.1 ≠ b)
  let EB := insert i.1 (GoodN.image Subtype.val)
  let EBbig := insert w₁.1 (insert w₂.1 EB)
  have hdg := lemma_midpoint_digraph hd hK hQ hR hdis hTF hF
  have hw_not_EB : ∀ w : R, (∀ u : R, ¬ H.Adj w u) → w.1 ∉ EB := by
    intro w hw_iso hwEB
    rcases Finset.mem_insert.mp hwEB with heq | hx'
    · exact hw_iso j0 (Subtype.ext heq.symm ▸ hij0)
    · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hx'
      exact hw_iso i (Subtype.ext heq.symm ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.symm)
  have hw_role : ∀ w : R, (∀ u : R, ¬ H.Adj w u) → hasRole K {q} R F t (w.1, true) := by
    intro w hw_iso
    refine ⟨w.2, ?_⟩
    by_cases hwD : w.1 ∈ inactiveSet K {q} R t
    · exact Or.inl hwD
    · refine Or.inr ⟨activeSet_mem_iff.mpr ⟨w.2, hwD⟩, fun u huw => ?_⟩
      exact hw_iso ⟨u, (activeSet_mem_iff.mp huw.2.1).1⟩
        (SimpleGraph.Adj.symm (G := H) (hdg.2.2.2.2.2 t htF u w.1 huw))
  have hw_unsupp : ∀ w : R, (∀ u : R, ¬ H.Adj w u) →
      ∀ e ∈ chargingArrows ρ, ρ.termS e = t →
      ∀ z, z ≠ e.2.1 → shiftArrow K {q} R F e.1 e.2.2 z → z ≠ w.1 := by
    intro w hw_iso e heC _ z _ hbz hzw
    have he1F : e.1 ∈ F := (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp heC).1).1).1
    have hbR : e.2.2 ∈ R := (activeSet_mem_iff.mp hbz.2.1).1
    exact hw_iso ⟨e.2.2, hbR⟩
      (SimpleGraph.Adj.symm (G := H) (hdg.2.2.2.2.2 e.1 he1F e.2.2 w.1 (hzw ▸ hbz)))
  have hbig_le := start_roles_budget hd hK hR hq hqR hTF hF
    (fun e he => selected_selectable e he) ρ htF EBbig
    (fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact hw_role w₁ hw1_iso
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact hw_role w₂ hw2_iso
        · exact ⟨(activeSet_mem_iff.mp (hEB_act x hx2).1).1, Or.inr (hEB_act x hx2).2⟩)
    (fun e heC het z hza hbz hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact hw_unsupp w₁ hw1_iso e heC het _ hza hbz rfl
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact hw_unsupp w₂ hw2_iso e heC het _ hza hbz rfl
        · exact hEB_notSupp e heC het z hza hbz hz2)
  have hbig_card : EBbig.card = EB.card + 2 := by
    rw [Finset.card_insert_of_notMem (by
      intro h; rcases Finset.mem_insert.mp h with h1 | h2
      · exact hw12 (Subtype.ext h1)
      · exact hw_not_EB w₁ hw1_iso h2),
      Finset.card_insert_of_notMem (hw_not_EB w₂ hw2_iso)]
  have hNi_le_EB' : degH i ≤ EB.card := hNi_le_EB
  omega

/-- Step-3 strictness for the empty barrier on an arbitrary even-order remainder. -/
theorem prop_sparse_step3_strict (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {R : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hR : (R : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqR : q ∉ R)
    (hTF : IsTriangleFree (compatGraph K R))
    (hEven : Even R.card)
    (hOddL : 2 ≤ oddComponentsCount (supportedUnblockedGraph K q R))
    (hEdge : ∃ u v : R, (unblockedGraph K {q} R).Adj u v)
    (hConv : InConvexPosition (insert q R))
    (hND : NonDomination K (insert q R) R) :
    ∃ Ω : Set (Fin d → ℝ), IsOpen Ω ∧ Ω ⊆ interior K ∧ Ω.Nonempty ∧
      ∃ cR : ℝ, 0 < cR ∧
        ∀ F : Finset (Fin d → ℝ), (F : Set (Fin d → ℝ)) ⊆ interior K →
          ((R.card : ℝ) / 2) * (F.card : ℝ) + cR * ((F.filter (fun t => t ∈ Ω)).card : ℝ) ≤
            ((activeOutputs K R q R F ∪ exclusiveInactiveOutputs K R q R F Ω).card : ℝ) := by
  have hs := step3_sparse_barrier hTF hOddL
  have hp := step3_patch_accounting hd hK hR hq hqR hTF hEven hOddL
    hEdge hConv hND hs
  exact strict_gain_of_accounting hd hK hR hq hqR hTF
    (Finset.Subset.refl R) hEven hs hp

private theorem case2_component_data
    {K : Set (Fin d → ℝ)} {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hCase2 : IsCase2Component K C q J) :
    (C : Set (Fin d → ℝ)) ⊆ frontier K ∧
    q ∈ frontier K ∧ q ∉ C ∧ IsTriangleFree (compatGraph K C) ∧
    J ⊆ C ∧ HasPerfectMatching (unblockedGraph K {q} J) ∧ Even J.card := by
  let R := geRemainderFinset K C
  obtain ⟨hC, hq, hqC, hTF, _, _, hPM, hcomp⟩ := hCase2
  obtain ⟨c, hc⟩ := hcomp
  have hJR : J ⊆ R := by
    intro x hx
    obtain ⟨hxr, _⟩ := (hc x).mp hx
    exact hxr
  have hRC : R ⊆ C := fun x hx => by
    simp only [R, geRemainderFinset, Finset.mem_filter] at hx
    exact hx.1
  let e : J → R := fun x => ⟨x.1, hJR x.2⟩
  have he : Function.Injective e := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : R => z.1) h)
  have hmem (x : J) : e x ∈ c.supp := by
    obtain ⟨_, hx⟩ := (hc x.1).mp x.2
    exact hx
  have hclosed (x : J) (y : R)
      (hadj : (unblockedGraph K {q} R).Adj (e x) y) : ∃ z, e z = y := by
    have hx := hmem x
    have hy : y ∈ c.supp := by
      change (unblockedGraph K {q} R).connectedComponentMk y = c
      exact (cc_adj hadj).symm.trans hx
    have hyJ : y.1 ∈ J := (hc y.1).mpr ⟨y.2, hy⟩
    exact ⟨⟨y.1, hyJ⟩, rfl⟩
  have hPMJ : HasPerfectMatching (unblockedGraph K {q} J) :=
    perfect_restrict hPM e he (fun _ _ h => h) hclosed
  have heven : Even J.card := by simpa using even_perfect hPMJ
  exact ⟨hC, hq, hqC, hTF, fun _ hx => hRC (hJR hx), hPMJ, heven⟩

section ComponentStrictHelpers

set_option maxHeartbeats 1600000 in
/-- **Case B of Proposition 4.2(2)** (TeX L1471–1508):
if `B` contains a vertex `i` of `J` and every vertex of `J` has `deg_{H[J]} ≥ 3`,
then `PatchAccounting K C q J B X` holds. -/
private lemma caseB_contradiction (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqC : q ∉ C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hJC : J ⊆ C) (hEven : Even J.card)
    (hND : NonDomination K (insert q C) C)
    {useLJ : Bool} {B X : Finset J}
    (hs : IsSparseBarrier K q J useLJ B X)
    (hdeg3 : ∀ v : J, 3 ≤ (Finset.univ.filter (fun u : J => (unblockedGraph K {q} J).Adj v u)).card)
    {i : J} (hiB : i ∈ B)
    (hnot : ¬ PatchAccounting K C q J B X) : False := by
  classical
  have hJ : (J : Set (Fin d → ℝ)) ⊆ frontier K := fun _ hx => hC (hJC hx)
  have hqJ : q ∉ J := fun h => hqC (hJC h)
  have hQ : (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K := by simpa using hq
  have hdisC : Disjoint ({q} : Finset (Fin d → ℝ)) C := by simp [hqC]
  have hdisJ : Disjoint ({q} : Finset (Fin d → ℝ)) J := by simp [hqJ]
  have hTFJ : IsTriangleFree (compatGraph K J) := triangle_free_subset hJC hTF
  obtain ⟨Ω, bad, ho, hsub, hne, _, hMulti⟩ :=
    lemma_multi_neighbor_patch hd hK hQ hC hdisC hTF (nd_union_singleton hND) (hJC i.2) 1 one_pos
  obtain ⟨F, hF, ρ, t, htF, htΩ, hno_exc, hg0⟩ := not_patch_accounting_witness hnot ho hsub hne
  have hm := multi_neighbor_deg_bound hd hK hC hq hqC hTF hJC hEven hF hs
    i.2 hMulti ρ htF htΩ hno_exc hg0 (hdeg3 i)
  obtain ⟨hNi_le_EB, _, hD2, hunch2, hsent0, hEB_act, hEB_notExt, hEB_notSupp, hSt_EB⟩ := hm
  let Ni := Finset.univ.filter (fun u : J => (unblockedGraph K {q} J).Adj i u)
  let GoodN := Ni.filter (fun u => ∀ b, bad = some b → u.1 ≠ b)
  let EB := insert i.1 (GoodN.image Subtype.val)
  have hNi3 : 3 ≤ Ni.card := hdeg3 i
  have hEB3 : 3 ≤ EB.card := hNi3.trans hNi_le_EB
  have hGood_ne : GoodN.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
    have : EB = {i.1} := by simp [EB, he]
    have : EB.card = 1 := by rw [this]; simp
    omega
  obtain ⟨u0, hu0⟩ := hGood_ne
  have hu0_adj : (unblockedGraph K {q} J).Adj i u0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu0).1).2
  have hP0 : PatchExclusionsHold K {q} C i.1 u0.1 Ω :=
    hMulti u0.1 (hJC u0.2) hu0_adj.1 hu0_adj.2 (Finset.mem_filter.mp hu0).2
  have hiW : i.1 ∈ activeSet K {q} J t := (hEB_act i.1 (Finset.mem_insert_self _ _)).1
  have hu0W : u0.1 ∈ activeSet K {q} J t :=
    (hEB_act u0.1 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu0))).1
  have hroles0 := patch_exclusions_roles hd hK hC hq hqC hTF hJC hF i.2 u0.2 hu0_adj hP0 ρ htF htΩ hiW hu0W
  have hiStart : isPathStart K {q} J F t i.1 := hroles0.1
  have hiUnch : ¬ ∃ e ∈ chargingArrows ρ, ρ.termS e = t ∧ e.2.2 = i.1 := hroles0.2.2.1
  have hiNotExt : ∀ e ∈ selectedArrows K q J F B X, e.1 = t →
      ¬ isTwoVertexPath K {q} J F (ρ.termS e) e.2.2 e.2.1 → ρ.extRole e ≠ (i.1, true) :=
    fun e heS het henc => hEB_notExt e heS het henc i.1 (Finset.mem_insert_self _ _)
  have hiNotSupp : ∀ e ∈ chargingArrows ρ, ρ.termS e = t →
      ∀ z, z ≠ e.2.1 → shiftArrow K {q} J F e.1 e.2.2 z → z ≠ i.1 :=
    fun e heC het z hza hbz h => hEB_notSupp e heC het z hza hbz (by rw [h]; exact Finset.mem_insert_self _ _)
  -- Setup `W, D, St, hfd, Starts, OddStarts, ChgStarts, SD, DJ, J0`
  have hdg := lemma_midpoint_digraph hd hK hQ hJ hdisJ hTFJ hF
  let W := activeSet K {q} J t
  let D := inactiveSet K {q} J t
  let St := (selectedArrows K q J F B X).filter (fun e => e.1 = t)
  have hD2' : D.card = 2 := hD2
  have hSt_le5 : St.card ≤ 5 := by
    have h1 : St.card + EB.card ≤ 8 := hSt_EB; omega
  have hWJ : W ⊆ J := fun x hx => (activeSet_mem_iff.mp hx).1
  have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
  have hfd : FuncDigraph W (shiftArrow K {q} J F t) :=
    ⟨fun _ _ h => h.2.1, fun _ _ h => h.1, fun _ h => h.2.2.1 rfl,
     hdg.2.2.2.1 t htF, hdg.2.2.2.2.1 t htF⟩
  let Starts := fdStarts W (shiftArrow K {q} J F t)
  let OddStarts := Starts.filter (fun s => Odd (fdPathLen hfd s))
  let ChgStarts := Starts.filter (fun s => ∃ e ∈ chargingArrows ρ, ρ.termS e = t ∧ e.2.2 = s)
  have hStarts_card : Starts.card = numDirectedPaths K {q} J F t := by
    unfold numDirectedPaths; congr 1; ext x; constructor
    · intro h; have hm := Finset.mem_filter.mp h; exact Finset.mem_filter.mpr ⟨hm.1, hm.1, hm.2⟩
    · intro h; have hm := Finset.mem_filter.mp h; exact Finset.mem_filter.mpr ⟨hm.1, hm.2.2⟩
  have hChg_card : ChgStarts.card = received ρ t := by
    symm; refine Finset.card_bij (fun e _ => e.2.2) ?_ ?_ ?_
    · intro e he; obtain ⟨heC, het⟩ := Finset.mem_filter.mp he
      have h2vt : isTwoVertexPath K {q} J F t e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h2vt.1.2.1, h2vt.2.1⟩, e, heC, het, rfl⟩
    · intro e₁ h1 e₂ h2 hbeq
      obtain ⟨h1C, h1t⟩ := Finset.mem_filter.mp h1; obtain ⟨h2C, h2t⟩ := Finset.mem_filter.mp h2
      obtain ⟨h1S, h12v⟩ := Finset.mem_filter.mp h1C; obtain ⟨h2S, h22v⟩ := Finset.mem_filter.mp h2C
      have haeq := hdg.2.2.2.2.1 t htF e₁.2.2 _ _ (h1t ▸ h12v).1 (hbeq ▸ (h2t ▸ h22v).1)
      exact ρ.charge_inj e₁ h1S e₂ h2S h12v h22v (h1t.trans h2t.symm) hbeq haeq
    · intro s hs; obtain ⟨_, e, heC, het, rfl⟩ := Finset.mem_filter.mp hs
      exact ⟨e, Finset.mem_filter.mpr ⟨heC, het⟩, rfl⟩
  have hChg_len2 : ∀ s ∈ ChgStarts, fdPathLen hfd s = 2 := by
    intro s hs; obtain ⟨hsS, e, heC, het, rfl⟩ := Finset.mem_filter.mp hs
    have h2vt : isTwoVertexPath K {q} J F t e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
    have ⟨hsW, hst⟩ := Finset.mem_filter.mp hsS
    have h1w : fdWalk (shiftArrow K {q} J F t) e.2.2 1 = some e.2.1 := by simp [fdWalk, (fdNext_eq_some hfd).mpr h2vt.1]
    have h2w : fdWalk (shiftArrow K {q} J F t) e.2.2 2 = none := by
      change (fdWalk (shiftArrow K {q} J F t) e.2.2 1).bind (fdNext (shiftArrow K {q} J F t)) = none
      rw [h1w, Option.bind_some]; unfold fdNext; rw [dif_neg (by push_neg; exact h2vt.2.2)]
    unfold fdPathLen; rw [dif_pos ⟨hsW, hst⟩]
    apply le_antisymm (Nat.find_min' (fdWalk_terminates hfd hsW hst) h2w)
    by_contra hlt'; push_neg at hlt'
    have h0' := fdWalk_none_mono (show Nat.find (fdWalk_terminates hfd hsW hst) ≤ 1 by omega)
      (Nat.find_spec (fdWalk_terminates hfd hsW hst))
    rw [h0'] at h1w; exact absurd h1w (by simp)
  have hOdd_disj_Chg : Disjoint OddStarts ChgStarts := by
    rw [Finset.disjoint_left]; intro s h1 h2
    have hodd := (Finset.mem_filter.mp h1).2; rw [hChg_len2 s h2] at hodd
    exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ hodd
  have hiS : i.1 ∈ Starts := Finset.mem_filter.mpr ⟨hiW, hiStart.2⟩
  have hiNC : i.1 ∉ ChgStarts := fun h => hiUnch (Finset.mem_filter.mp h).2
  have hOdd_le2 : OddStarts.card ≤ 2 := by
    have hle := (Finset.card_union_of_disjoint hOdd_disj_Chg).symm ▸
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    rw [hStarts_card, hChg_card] at hle; unfold uncharged at hunch2; omega
  -- Sparse barrier `SD` for `D = {u, v}`
  obtain ⟨u, v, huv, hDuv⟩ := Finset.card_eq_two.mp hD2'
  have huD : u ∈ D := hDuv ▸ Finset.mem_insert_self u {v}
  have hvD : v ∈ D := hDuv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have huJ : u ∈ J := (inactive_light huD).1; have hvJ : v ∈ J := (inactive_light hvD).1
  obtain ⟨XD, hXDX, hSD_bound⟩ := hs.2.1 ⟨u, huJ⟩ ⟨v, hvJ⟩ (inactive_supported_pair hq (hF htF) huD hvD huv)
  let uJ : J := ⟨u, huJ⟩; let vJ : J := ⟨v, hvJ⟩
  let SD : Finset J := B ∪ {uJ, vJ} ∪ XD
  let DJ : Finset J := {uJ, vJ}
  have hDJ_card : DJ.card = 2 := Finset.card_pair (fun h => huv (congrArg Subtype.val h))
  have hDJ_sub : DJ ⊆ SD := fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hiSD : i ∈ SD := Finset.mem_union_left _ (Finset.mem_union_left _ hiB)
  have hDSD_mem : ∀ x : J, x.1 ∈ D ↔ x ∈ DJ := fun x => by
    simp only [DJ, hDuv, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.imp Subtype.ext Subtype.ext, fun h => h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
  have hiND : i ∉ DJ := fun h => (activeSet_mem_iff.mp hiW).2 ((hDSD_mem i).mpr h)
  let J0 := if useLJ then supportedUnblockedGraph K q J else unblockedGraph K {q} J
  have hH_to_J0 : ∀ x y : J, (unblockedGraph K {q} J).Adj x y → J0.Adj x y := fun x y hxy => by
    cases useLJ
    · exact hxy
    · exact Or.inl ⟨hxy.1, hxy.2 q (Finset.mem_singleton_self q)⟩
  have hSD_le_odd : SD.card ≤ oddComponentsCount (J0.induce {w : J | w ∉ SD}) := by
    dsimp only at hSD_bound; convert hSD_bound using 1
    · congr 1; ext x; simp [SD, uJ, vJ, Finset.mem_union, Finset.mem_insert]
    · exact oddComponentsCount_induce_congr (by ext x; simp [SD, uJ, vJ, Finset.mem_union, Finset.mem_insert])
  let pickSD : Finset (Fin d → ℝ) → Fin d → ℝ := fun O =>
    if h1 : ∃ x ∈ O, ∃ hx : x ∈ J, (⟨x, hx⟩ : J) ∈ SD then Classical.choose h1
    else if h2 : O.Nonempty then Classical.choose h2 else 0
  have hpickSD : ∀ O : Finset (Fin d → ℝ), O.Nonempty → pickSD O ∈ O := fun O hO => by
    unfold pickSD; by_cases h1 : ∃ x ∈ O, ∃ hx : x ∈ J, (⟨x, hx⟩ : J) ∈ SD
    · rw [dif_pos h1]; exact (Classical.choose_spec h1).1
    · rw [dif_neg h1, dif_pos hO]; exact Classical.choose_spec hO
  have hmatch_for : ∀ (fl : (Fin d → ℝ) → Bool),
      ∃ (OddCyc : Finset (Finset (Fin d → ℝ))) (mateJ : J → J),
        (∀ O ∈ OddCyc, O ⊆ W ∧ Odd O.card ∧ 3 ≤ O.card ∧
          ∃ (f : Fin O.card → Fin d → ℝ), Function.Injective f ∧
            (∀ r, f r ∈ O) ∧ (∀ r, shiftArrow K {q} J F t (f r) (f (finSucc r)))) ∧
        (∀ O₁ ∈ OddCyc, ∀ O₂ ∈ OddCyc, O₁ ≠ O₂ → Disjoint O₁ O₂) ∧
        (∀ (k : ℕ) (f : Fin k → Fin d → ℝ), Odd k → 3 ≤ k → Function.Injective f →
          (∀ r, shiftArrow K {q} J F t (f r) (f (finSucc r))) → ∃ O ∈ OddCyc, ∀ r, f r ∈ O) ∧
        Function.Involutive mateJ ∧
        (∀ x ∈ DJ, mateJ x = x) ∧
        (∀ x, mateJ x ≠ x → J0.Adj x (mateJ x)) ∧
        (∀ x, mateJ x ≠ x → shiftArrow K {q} J F t x.1 (mateJ x).1 ∨ shiftArrow K {q} J F t (mateJ x).1 x.1) ∧
        (∀ s ∈ Starts, fdPathLen hfd s = 2 →
          ∀ (hsJ : s ∈ J) (heJ : fdPathEnd hfd s ∈ J),
            mateJ ⟨s, hsJ⟩ = ⟨fdPathEnd hfd s, heJ⟩ ∧ mateJ ⟨fdPathEnd hfd s, heJ⟩ = ⟨s, hsJ⟩) ∧
        (∀ x : J, x ∉ DJ → (mateJ x = x ↔
          (∃ s ∈ OddStarts, x.1 = if fl s then fdPathEnd hfd s else s) ∨
          (∃ O ∈ OddCyc, x.1 = pickSD O))) := by
    intro fl
    obtain ⟨OddCyc, mate, hOC, hOCdisj, _, hOCall, hinv, hfixOut, hadjM, h2match, hfixW⟩ :=
      fd_involution_matching hfd fl pickSD hpickSD
    have hmateJ_mem : ∀ x : J, mate x.1 ∈ J := fun x => by
      by_cases hxW : x.1 ∈ W
      · by_cases hfx : mate x.1 = x.1
        · rw [hfx]; exact x.2
        · rcases hadjM x.1 hfx with h1 | h2
          · exact hWJ (hfd.mem_right _ _ h1)
          · exact hWJ (hfd.mem_left _ _ h2)
      · rw [hfixOut x.1 hxW]; exact x.2
    let mateJ : J → J := fun x => ⟨mate x.1, hmateJ_mem x⟩
    refine ⟨OddCyc, mateJ, hOC, hOCdisj, hOCall, fun x => Subtype.ext (hinv x.1), ?_, ?_, ?_, ?_, ?_⟩
    · intro x hxD; exact Subtype.ext (hfixOut x.1 fun h => (activeSet_mem_iff.mp h).2 ((hDSD_mem x).mpr hxD))
    · intro x hne
      have hne1 : mate x.1 ≠ x.1 := fun h => hne (Subtype.ext h)
      rcases hadjM x.1 hne1 with h1 | h2
      · exact hH_to_J0 _ _ (hdg.2.2.2.2.2 t htF x.1 (mate x.1) h1)
      · exact hH_to_J0 _ _ (SimpleGraph.Adj.symm (G := unblockedGraph K {q} J) (hdg.2.2.2.2.2 t htF (mate x.1) x.1 h2))
    · intro x hne; exact hadjM x.1 (fun h => hne (Subtype.ext h))
    · intro s hs hlen hsJ heJ
      have ⟨h1, h2⟩ := h2match s hs hlen; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
    · intro x hxND
      have hxW : x.1 ∈ W := activeSet_mem_iff.mpr ⟨x.2, fun h => hxND ((hDSD_mem x).mp h)⟩
      constructor
      · intro hfx
        rcases (hfixW x.1 hxW).mp (congrArg Subtype.val hfx) with ⟨s, hs, hodd, heq⟩ | ⟨O, hO, heq⟩
        · exact Or.inl ⟨s, Finset.mem_filter.mpr ⟨hs, hodd⟩, heq⟩
        · exact Or.inr ⟨O, hO, heq⟩
      · rintro (⟨s, hs, heq⟩ | ⟨O, hO, heq⟩)
        · exact Subtype.ext ((hfixW x.1 hxW).mpr (Or.inl ⟨s, (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2, heq⟩))
        · exact Subtype.ext ((hfixW x.1 hxW).mpr (Or.inr ⟨O, hO, heq⟩))
  obtain ⟨OddCyc, mateL, hOC, hOCdisj, hOCall, hinvL, hDfixL, hadjL, harrL, h2mL, hfixL⟩ :=
    hmatch_for (fun _ => false)
  let M0Set := OddCyc.filter (fun O => ∀ x ∈ O, ∀ hx : x ∈ J, (⟨x, hx⟩ : J) ∉ SD)
  let M1Set := OddCyc.filter (fun O => ∃ x ∈ O, ∃ hx : x ∈ J, (⟨x, hx⟩ : J) ∈ SD)
  -- `M0Set.card ≤ 1` (since `St.card ≤ 5`)
  have hM0_le1 : M0Set.card ≤ 1 := by
    by_contra hgt
    obtain ⟨O₁, hO1, O₂, hO2, hO12⟩ := Finset.one_lt_card.mp (by omega : 1 < M0Set.card)
    have hO1A := (Finset.mem_filter.mp hO1).1; have hO2A := (Finset.mem_filter.mp hO2).1
    obtain ⟨h1W, h1odd, h1ge3, f₁, h1inj, h1O, h1arr⟩ := hOC O₁ hO1A
    obtain ⟨h2W, h2odd, h2ge3, f₂, h2inj, h2O, h2arr⟩ := hOC O₂ hO2A
    have h5_1 := (oddCyc_selected_card hs htF hDne (hdg.2.2.2.2.2 t htF)
      (h1W.trans hWJ) h1odd h1ge3 h1inj h1O h1arr).2
      (fun r hB => (Finset.mem_filter.mp hO1).2 (f₁ r) (h1O r) _ (Finset.mem_union_left _ (Finset.mem_union_left _ hB)))
    have h5_2 := (oddCyc_selected_card hs htF hDne (hdg.2.2.2.2.2 t htF)
      (h2W.trans hWJ) h2odd h2ge3 h2inj h2O h2arr).2
      (fun r hB => (Finset.mem_filter.mp hO2).2 (f₂ r) (h2O r) _ (Finset.mem_union_left _ (Finset.mem_union_left _ hB)))
    have hdisj_St : Disjoint (St.filter (fun e => e.2.1 ∈ O₁ ∧ e.2.2 ∈ O₁))
        (St.filter (fun e => e.2.1 ∈ O₂ ∧ e.2.2 ∈ O₂)) := by
      rw [Finset.disjoint_left]; intro e he1 he2
      exact Finset.disjoint_left.mp (hOCdisj O₁ hO1A O₂ hO2A hO12)
        (Finset.mem_filter.mp he1).2.1 (Finset.mem_filter.mp he2).2.1
    have hcard_u := Finset.card_le_card (Finset.union_subset
      (Finset.filter_subset (fun e => e.2.1 ∈ O₁ ∧ e.2.2 ∈ O₁) St)
      (Finset.filter_subset (fun e => e.2.1 ∈ O₂ ∧ e.2.2 ∈ O₂) St))
    rw [Finset.card_union_of_disjoint hdisj_St] at hcard_u
    have h5_1' : 5 ≤ (St.filter (fun e => e.2.1 ∈ O₁ ∧ e.2.2 ∈ O₁)).card := h5_1
    have h5_2' : 5 ≤ (St.filter (fun e => e.2.1 ∈ O₂ ∧ e.2.2 ∈ O₂)).card := h5_2
    omega
  have hbarL := involution_matching_barrier J0 SD DJ hDJ_sub mateL hinvL hDfixL hadjL
  let ExpOutL := Finset.univ.filter (fun x : J => x ∉ SD ∧ mateL x = x)
  let ExpSDL := SD.filter (fun x : J => x ∉ DJ ∧ mateL x = x)
  have hSD_ge2 : 2 ≤ SD.card := hDJ_card ▸ Finset.card_le_card hDJ_sub
  -- `i` CANNOT start an odd path (else `i ∈ ExpSDL` and `ExpOutL ≤ (OddStarts.erase i.1).card + M0 ≤ 1 + 1`,
  -- contradicting `SD + 1 ≤ ExpOutL + SD - 2`!)
  have hiEven : Even (fdPathLen hfd i.1) := by
    by_contra hnotEv
    have hiOdd : Odd (fdPathLen hfd i.1) := Nat.not_even_iff_odd.mp hnotEv
    have hiO : i.1 ∈ OddStarts := Finset.mem_filter.mpr ⟨hiS, hiOdd⟩
    have hiFix : mateL i = i := (hfixL i hiND).mpr (Or.inl ⟨i.1, hiO, rfl⟩)
    have h1_ExpSD : 1 ≤ ExpSDL.card :=
      Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨hiSD, hiND, hiFix⟩⟩
    have hExpOut_le : ExpOutL.card ≤ (OddStarts.erase i.1).card + M0Set.card := by
      let E1 := ExpOutL.filter (fun x : J => ∃ s ∈ OddStarts.erase i.1, x.1 = s)
      let E2 := ExpOutL.filter (fun x : J => ∃ O ∈ M0Set, x.1 = pickSD O)
      have hcov : ExpOutL ⊆ E1 ∪ E2 := by
        intro x hx; obtain ⟨_, hxNSD, hfx⟩ := Finset.mem_filter.mp hx
        rcases (hfixL x (fun h => hxNSD (hDJ_sub h))).mp hfx with ⟨s, hs, heq⟩ | ⟨O, hO, heq⟩
        · have hne : s ≠ i.1 := fun h => hxNSD (by convert hiSD using 1; exact Subtype.ext (heq.trans h))
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, s, Finset.mem_erase.mpr ⟨hne, hs⟩, by simpa using heq⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, O, Finset.mem_filter.mpr ⟨hO, ?_⟩, heq⟩)
          by_contra hmeet; push_neg at hmeet
          have hpk : (⟨pickSD O, hWJ ((hOC O hO).1 (hpickSD O (Finset.card_pos.mp (by have := (hOC O hO).2.2.1; omega))))⟩ : J) ∈ SD := by
            simp only [pickSD, dif_pos hmeet]; exact (Classical.choose_spec hmeet).2.choose_spec
          exact hxNSD (by convert hpk using 1; exact Subtype.ext heq)
      have hE1 : E1.card ≤ (OddStarts.erase i.1).card := Finset.card_le_card_of_injOn Subtype.val
        (fun x hx => by obtain ⟨_, s, hs, rfl⟩ := Finset.mem_filter.mp hx; exact hs)
        (fun _ _ _ _ h => Subtype.ext h)
      have hE2 : E2.card ≤ M0Set.card := Finset.card_le_card_of_injOn
        (fun x => if h : ∃ O ∈ M0Set, x.1 = pickSD O then Classical.choose h else ∅)
        (fun x hx => by have h := (Finset.mem_filter.mp hx).2; simp only [dif_pos h]; exact (Classical.choose_spec h).1)
        (fun x₁ h1 x₂ h2 heq => by
          have he1 := (Finset.mem_filter.mp h1).2; have he2 := (Finset.mem_filter.mp h2).2
          simp only [dif_pos he1, dif_pos he2] at heq
          exact Subtype.ext ((Classical.choose_spec he1).2.trans ((congrArg pickSD heq).trans (Classical.choose_spec he2).2.symm)))
      exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hE1 hE2))
    have her : (OddStarts.erase i.1).card + 1 = OddStarts.card := Finset.card_erase_add_one hiO
    have hbar1 : oddComponentsCount (J0.induce {w : J | w ∉ SD}) + ExpSDL.card ≤
        ExpOutL.card + (SD.card - DJ.card) := hbarL.1
    rw [hDJ_card] at hbar1
    omega
  -- Since `i.1 ∈ Starts \ ChgStarts` is EVEN, `OddStarts.card ≤ 1`!
  have hOdd_le1 : OddStarts.card ≤ 1 := by
    have hsub : OddStarts ∪ insert i.1 ChgStarts ⊆ Starts :=
      Finset.union_subset (Finset.filter_subset _ _)
        (Finset.insert_subset_iff.mpr ⟨hiS, Finset.filter_subset _ _⟩)
    have hdisj : Disjoint OddStarts (insert i.1 ChgStarts) := by
      rw [Finset.disjoint_left]; intro s hsO hsI
      rcases Finset.mem_insert.mp hsI with rfl | hsC
      · exact Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hsO).2 hiEven
      · exact Finset.disjoint_left.mp hOdd_disj_Chg hsO hsC
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hiNC, hStarts_card, hChg_card] at hle
    unfold uncharged at hunch2; omega
  -- Bound `ExpOutL.card ≤ OddStarts.card + M0Set.card` and `M1Set.card ≤ ExpSDL.card` → TIGHT!
  have hExpOut_le : ExpOutL.card ≤ OddStarts.card + M0Set.card := by
    let E1 := ExpOutL.filter (fun x : J => ∃ s ∈ OddStarts, x.1 = s)
    let E2 := ExpOutL.filter (fun x : J => ∃ O ∈ M0Set, x.1 = pickSD O)
    have hcov : ExpOutL ⊆ E1 ∪ E2 := by
      intro x hx; obtain ⟨_, hxNSD, hfx⟩ := Finset.mem_filter.mp hx
      rcases (hfixL x (fun h => hxNSD (hDJ_sub h))).mp hfx with ⟨s, hs, heq⟩ | ⟨O, hO, heq⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, s, hs, by simpa using heq⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, O, Finset.mem_filter.mpr ⟨hO, ?_⟩, heq⟩)
        by_contra hmeet; push_neg at hmeet
        have hpk : (⟨pickSD O, hWJ ((hOC O hO).1 (hpickSD O (Finset.card_pos.mp (by have := (hOC O hO).2.2.1; omega))))⟩ : J) ∈ SD := by
          simp only [pickSD, dif_pos hmeet]; exact (Classical.choose_spec hmeet).2.choose_spec
        exact hxNSD (by convert hpk using 1; exact Subtype.ext heq)
    have hE1 : E1.card ≤ OddStarts.card := Finset.card_le_card_of_injOn Subtype.val
      (fun x hx => by obtain ⟨_, s, hs, rfl⟩ := Finset.mem_filter.mp hx; exact hs)
      (fun _ _ _ _ h => Subtype.ext h)
    have hE2 : E2.card ≤ M0Set.card := Finset.card_le_card_of_injOn
      (fun x => if h : ∃ O ∈ M0Set, x.1 = pickSD O then Classical.choose h else ∅)
      (fun x hx => by have h := (Finset.mem_filter.mp hx).2; simp only [dif_pos h]; exact (Classical.choose_spec h).1)
      (fun x₁ h1 x₂ h2 heq => by
        have he1 := (Finset.mem_filter.mp h1).2; have he2 := (Finset.mem_filter.mp h2).2
        simp only [dif_pos he1, dif_pos he2] at heq
        exact Subtype.ext ((Classical.choose_spec he1).2.trans ((congrArg pickSD heq).trans (Classical.choose_spec he2).2.symm)))
    exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hE1 hE2))
  have hM1_le : M1Set.card ≤ ExpSDL.card := by
    let mapM1 : Finset (Fin d → ℝ) → J := fun O =>
      if h : O ∈ M1Set then
        ⟨pickSD O, hWJ ((hOC O (Finset.mem_filter.mp h).1).1
          (hpickSD O (Finset.card_pos.mp (by have := (hOC O (Finset.mem_filter.mp h).1).2.2.1; omega))))⟩
      else uJ
    refine Finset.card_le_card_of_injOn mapM1 ?_ ?_
    · intro O hO; have hO' : O ∈ M1Set := Finset.mem_coe.mp hO
      have hOA := (Finset.mem_filter.mp hO').1; have hmeet := (Finset.mem_filter.mp hO').2
      have hpkO := hpickSD O (Finset.card_pos.mp (by have := (hOC O hOA).2.2.1; omega))
      have hpkW := (hOC O hOA).1 hpkO
      have hpkSD : (⟨pickSD O, hWJ hpkW⟩ : J) ∈ SD := by
        simp only [pickSD, dif_pos hmeet]; exact (Classical.choose_spec hmeet).2.choose_spec
      have hpkND : (⟨pickSD O, hWJ hpkW⟩ : J) ∉ DJ := fun h => (activeSet_mem_iff.mp hpkW).2 ((hDSD_mem _).mpr h)
      have hval : mapM1 O = ⟨pickSD O, hWJ hpkW⟩ := by dsimp only [mapM1]; rw [dif_pos hO']
      rw [hval]
      exact Finset.mem_filter.mpr ⟨hpkSD, hpkND, (hfixL _ hpkND).mpr (Or.inr ⟨O, hOA, rfl⟩)⟩
    · intro O₁ h1 O₂ h2 heq
      have h1' : O₁ ∈ M1Set := Finset.mem_coe.mp h1; have h2' : O₂ ∈ M1Set := Finset.mem_coe.mp h2
      have h1A := (Finset.mem_filter.mp h1').1; have h2A := (Finset.mem_filter.mp h2').1
      have hp1 := hpickSD O₁ (Finset.card_pos.mp (by have := (hOC O₁ h1A).2.2.1; omega))
      have hp2 := hpickSD O₂ (Finset.card_pos.mp (by have := (hOC O₂ h2A).2.2.1; omega))
      have hv1 : (mapM1 O₁).1 = pickSD O₁ := by dsimp only [mapM1]; rw [dif_pos h1']
      have hv2 : (mapM1 O₂).1 = pickSD O₂ := by dsimp only [mapM1]; rw [dif_pos h2']
      by_contra hne
      exact Finset.disjoint_left.mp (hOCdisj O₁ h1A O₂ h2A hne) hp1 ((hv1.symm.trans ((congrArg Subtype.val heq).trans hv2)) ▸ hp2)
  have hbarL1 : oddComponentsCount (J0.induce {w : J | w ∉ SD}) + ExpSDL.card ≤
      ExpOutL.card + (SD.card - DJ.card) := hbarL.1
  rw [hDJ_card] at hbarL1
  have hOdd1 : OddStarts.card = 1 := by omega
  have hM0_1 : M0Set.card = 1 := by omega
  have hM1_0 : M1Set.card = 0 := by omega
  have htightL : oddComponentsCount (J0.induce {w : J | w ∉ SD}) = ExpOutL.card + (SD.card - DJ.card) := by
    rw [hDJ_card]; omega
  obtain ⟨_, hMatL_SD, hExpL_prop, hSD_uniqL⟩ := hbarL.2 htightL
  obtain ⟨P_s, hPs_eq⟩ := Finset.card_eq_one.mp hOdd1
  obtain ⟨O, hO_eq⟩ := Finset.card_eq_one.mp hM0_1
  have hPs_mem : P_s ∈ OddStarts := hPs_eq ▸ Finset.mem_singleton_self P_s
  have hPs_S : P_s ∈ Starts := (Finset.mem_filter.mp hPs_mem).1
  have hPs_W : P_s ∈ W := (Finset.mem_filter.mp hPs_S).1
  have hPs_st : ∀ u, ¬ shiftArrow K {q} J F t u P_s := (Finset.mem_filter.mp hPs_S).2
  have hPs_J : P_s ∈ J := hWJ hPs_W
  have hO_mem : O ∈ M0Set := hO_eq ▸ Finset.mem_singleton_self O
  have hO_A : O ∈ OddCyc := (Finset.mem_filter.mp hO_mem).1
  have hO_avoid : ∀ x ∈ O, ∀ hx : x ∈ J, (⟨x, hx⟩ : J) ∉ SD := (Finset.mem_filter.mp hO_mem).2
  obtain ⟨hOW, hOodd, hOge3, fO, hfOinj, hfOO, hfOarr⟩ := hOC O hO_A
  have hOC_eq : OddCyc = {O} := by
    have hsub : OddCyc ⊆ M0Set ∪ M1Set := fun O' hO' => by
      by_cases hm : ∃ x ∈ O', ∃ hx : x ∈ J, (⟨x, hx⟩ : J) ∈ SD
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hO', hm⟩)
      · push_neg at hm; exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hO', hm⟩)
    rw [hO_eq, Finset.card_eq_zero.mp hM1_0, Finset.union_empty] at hsub
    exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hO_A)
  have hL5 : 5 ≤ St.card := by
    have h5 := (oddCyc_selected_card hs htF hDne (hdg.2.2.2.2.2 t htF)
      (hOW.trans hWJ) hOodd hOge3 hfOinj hfOO hfOarr).2
      (fun r hB => hO_avoid (fO r) (hfOO r) _ (Finset.mem_union_left _ (Finset.mem_union_left _ hB)))
    exact h5.trans (Finset.card_le_card (Finset.filter_subset _ _))
  set vO := pickSD O
  have hvO_O : vO ∈ O := hpickSD O (Finset.card_pos.mp (by omega))
  have hvO_W : vO ∈ W := hOW hvO_O; have hvO_J : vO ∈ J := hWJ hvO_W
  have hvO_NSD : (⟨vO, hvO_J⟩ : J) ∉ SD := hO_avoid vO hvO_O hvO_J
  have hvO_ND : (⟨vO, hvO_J⟩ : J) ∉ DJ := fun h => hvO_NSD (hDJ_sub h)
  let Grem := J0.induce {w : J | w ∉ SD}
  let U_O := Grem.connectedComponentMk ⟨⟨vO, hvO_J⟩, hvO_NSD⟩
  have hvO_ExpL : (⟨vO, hvO_J⟩ : J) ∈ ExpOutL :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvO_NSD, (hfixL _ hvO_ND).mpr (Or.inr ⟨O, hO_A, rfl⟩)⟩
  have hPs_ND : (⟨P_s, hPs_J⟩ : J) ∉ DJ := fun h => (activeSet_mem_iff.mp hPs_W).2 ((hDSD_mem _).mpr h)
  have hPs_fixL : mateL ⟨P_s, hPs_J⟩ = ⟨P_s, hPs_J⟩ := (hfixL _ hPs_ND).mpr (Or.inl ⟨P_s, hPs_mem, rfl⟩)
  have hPs_NSD : (⟨P_s, hPs_J⟩ : J) ∉ SD := fun hSD => (hMatL_SD ⟨P_s, hPs_J⟩ hSD hPs_ND).1 hPs_fixL
  have hPs_ne_vO : (⟨P_s, hPs_J⟩ : J) ≠ ⟨vO, hvO_J⟩ := by
    intro heq
    have heq' : P_s = vO := congrArg Subtype.val heq
    have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
      (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
      (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (himg.symm ▸ hvO_O)
    have hpr := hfOarr (finPred r); rw [finSucc_finPred_eq hOge3 r, hr, ← heq'] at hpr
    exact hPs_st _ hpr
  have hPs_ne_UO : Grem.connectedComponentMk ⟨⟨P_s, hPs_J⟩, hPs_NSD⟩ ≠ U_O := fun hcc =>
    hPs_ne_vO (((hExpL_prop ⟨vO, hvO_J⟩ hvO_ExpL hvO_NSD).2 ⟨⟨P_s, hPs_J⟩, hPs_NSD⟩ hcc).1 hPs_fixL)
  -- Right-exposing matching `mateR` (`fl = fun _ => true`) to get `P_e ∉ SD` and `cc(P_e) ≠ U_O`
  set P_e := fdPathEnd hfd P_s
  have hPe_W : P_e ∈ W := fdWalk_mem hfd hPs_W _ _ (fdPathAt_spec hfd hPs_W hPs_st (by have := fdPathLen_pos hfd hPs_W hPs_st; omega))
  have hPe_J : P_e ∈ J := hWJ hPe_W
  have hPe_ND : (⟨P_e, hPe_J⟩ : J) ∉ DJ := fun h => (activeSet_mem_iff.mp hPe_W).2 ((hDSD_mem _).mpr h)
  obtain ⟨OddCycR, mateR, hOCR, _, hOCallR, hinvR, hDfixR, hadjR, _, _, hfixR⟩ :=
    hmatch_for (fun _ => true)
  have hOCR_eq : OddCycR = {O} := by
    have hO_in_R : O ∈ OddCycR := by
      obtain ⟨O', hO'R, hO'mem⟩ := hOCallR O.card fO hOodd hOge3 hfOinj hfOarr
      obtain ⟨_, h'odd, h'ge3, f', hf'inj, hf'O, hf'arr⟩ := hOCR O' hO'R
      obtain ⟨O'', hO''L, hO''mem⟩ := hOCall O'.card f' h'odd h'ge3 hf'inj hf'arr
      have hO''eq : O'' = O := Finset.mem_singleton.mp (hOC_eq ▸ hO''L)
      have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
        (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
        (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
      have himg' : Finset.univ.image f' = O' := Finset.eq_of_subset_of_card_le
        (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hf'O r)
        (by rw [Finset.card_image_of_injective _ hf'inj, Finset.card_univ, Fintype.card_fin])
      have hsub1 : O ⊆ O' := fun x hx => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hx); exact hO'mem r
      have hsub2 : O' ⊆ O := fun x hx => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (himg'.symm ▸ hx); exact hO''eq ▸ hO''mem r
      exact (Finset.Subset.antisymm hsub2 hsub1) ▸ hO'R
    refine Finset.Subset.antisymm (fun O' hO'R => ?_) (Finset.singleton_subset_iff.mpr hO_in_R)
    obtain ⟨_, h'odd, h'ge3, f', hf'inj, hf'O, hf'arr⟩ := hOCR O' hO'R
    obtain ⟨O'', hO''L, hO''mem⟩ := hOCall O'.card f' h'odd h'ge3 hf'inj hf'arr
    have hO''eq : O'' = O := Finset.mem_singleton.mp (hOC_eq ▸ hO''L)
    have himg' : Finset.univ.image f' = O' := Finset.eq_of_subset_of_card_le
      (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hf'O r)
      (by rw [Finset.card_image_of_injective _ hf'inj, Finset.card_univ, Fintype.card_fin])
    have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
      (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
      (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
    have hsub1 : O' ⊆ O := fun x hx => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (himg'.symm ▸ hx); exact hO''eq ▸ hO''mem r
    obtain ⟨r0, _, hr0⟩ := Finset.mem_image.mp (himg.symm ▸ hsub1 (hf'O ⟨0, by omega⟩))
    have hstep : ∀ x ∈ O', ∀ y, shiftArrow K {q} J F t x y → y ∈ O' := fun x hx y hxy => by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (himg'.symm ▸ hx)
      rw [hdg.2.2.2.2.1 t htF (f' r) y _ hxy (hf'arr r)]; exact hf'O _
    have hall : ∀ n : ℕ, fO ⟨(r0.1 + n) % O.card, Nat.mod_lt _ (by omega)⟩ ∈ O' := by
      intro n; induction n with
      | zero => simpa [Nat.mod_eq_of_lt r0.2, hr0] using hf'O ⟨0, by omega⟩
      | succ n ih =>
        have hs_eq : finSucc (⟨(r0.1 + n) % O.card, Nat.mod_lt _ (by omega)⟩ : Fin O.card) =
            ⟨(r0.1 + (n + 1)) % O.card, Nat.mod_lt _ (by omega)⟩ := by ext; simp [finSucc, Nat.add_assoc]
        exact hstep _ ih _ (hs_eq ▸ hfOarr _)
    have hsub2 : O ⊆ O' := fun x hx => by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hx)
      have hmod : (r0.1 + (r.1 + O.card - r0.1)) % O.card = r.1 := by
        have : r0.1 + (r.1 + O.card - r0.1) = O.card + r.1 := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt r.2]
      convert hall (r.1 + O.card - r0.1) using 2; ext; exact hmod.symm
    exact Finset.mem_singleton.mpr (Finset.Subset.antisymm hsub1 hsub2)
  have hbarR := involution_matching_barrier J0 SD DJ hDJ_sub mateR hinvR hDfixR hadjR
  let ExpOutR := Finset.univ.filter (fun x : J => x ∉ SD ∧ mateR x = x)
  have hExpOutR_le : ExpOutR.card ≤ 2 := by
    have hsub : ExpOutR ⊆ {⟨P_e, hPe_J⟩, ⟨vO, hvO_J⟩} := by
      intro x hx; obtain ⟨_, hxNSD, hfx⟩ := Finset.mem_filter.mp hx
      rcases (hfixR x (fun h => hxNSD (hDJ_sub h))).mp hfx with ⟨s, hs, heq⟩ | ⟨O', hO', heq⟩
      · have hs_eq : s = P_s := Finset.mem_singleton.mp (hPs_eq ▸ hs); rw [hs_eq] at heq
        exact Finset.mem_insert.mpr (Or.inl (Subtype.ext (by simpa [P_e] using heq)))
      · have hO'_eq : O' = O := Finset.mem_singleton.mp (hOCR_eq ▸ hO'); rw [hO'_eq] at heq
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext heq)))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have htightR : oddComponentsCount (J0.induce {w : J | w ∉ SD}) = ExpOutR.card + (SD.card - DJ.card) := by
    have h1 : oddComponentsCount (J0.induce {w : J | w ∉ SD}) +
        (SD.filter (fun x : J => x ∉ DJ ∧ mateR x = x)).card ≤ ExpOutR.card + (SD.card - DJ.card) := hbarR.1
    rw [hDJ_card] at h1 ⊢; omega
  obtain ⟨_, hMatR_SD, hExpR_prop, _⟩ := hbarR.2 htightR
  have hPe_fixR : mateR ⟨P_e, hPe_J⟩ = ⟨P_e, hPe_J⟩ := (hfixR _ hPe_ND).mpr (Or.inl ⟨P_s, hPs_mem, by simp [P_e]⟩)
  have hPe_NSD : (⟨P_e, hPe_J⟩ : J) ∉ SD := fun hSD => (hMatR_SD ⟨P_e, hPe_J⟩ hSD hPe_ND).1 hPe_fixR
  have hvO_ExpR : (⟨vO, hvO_J⟩ : J) ∈ ExpOutR :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvO_NSD, (hfixR _ hvO_ND).mpr (Or.inr ⟨O, hOCR_eq ▸ Finset.mem_singleton_self O, rfl⟩)⟩
  have hPe_ne_vO : (⟨P_e, hPe_J⟩ : J) ≠ ⟨vO, hvO_J⟩ := by
    intro heq
    have heq' : P_e = vO := congrArg Subtype.val heq
    have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
      (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
      (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (himg.symm ▸ hvO_O)
    exact fdPathAt_end hfd hPs_W hPs_st _ (heq'.symm ▸ hr ▸ hfOarr r)
  have hPe_ne_UO : Grem.connectedComponentMk ⟨⟨P_e, hPe_J⟩, hPe_NSD⟩ ≠ U_O := fun hcc =>
    hPe_ne_vO (((hExpR_prop ⟨vO, hvO_J⟩ hvO_ExpR hvO_NSD).2 ⟨⟨P_e, hPe_J⟩, hPe_NSD⟩ hcc).1 hPe_fixR)
  -- Now follow the even path `P_0` starting at `i.1 ∈ B ⊆ SD` to prove `e_0 := fdPathEnd hfd i.1` lies outside `SD ∪ U_O`!
  set len0 := fdPathLen hfd i.1
  have hlen0_ge2 : 2 ≤ len0 := by have := fdPathLen_pos hfd hiW hiStart.2; rcases hiEven with ⟨m, hm⟩; omega
  have hP0_W : ∀ k < len0, fdPathAt hfd i.1 k ∈ W := fun k hk =>
    fdWalk_mem hfd hiW k _ (fdPathAt_spec hfd hiW hiStart.2 hk)
  have hi_ne_Ps : i.1 ≠ P_s := fun h =>
    Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hPs_mem).2 (h ▸ hiEven)
  have hP0_nofix : ∀ (k : ℕ) (hk : k < len0),
      mateL ⟨fdPathAt hfd i.1 k, hWJ (hP0_W k hk)⟩ ≠ ⟨fdPathAt hfd i.1 k, hWJ (hP0_W k hk)⟩ := by
    intro k hk hfx
    have hND : (⟨fdPathAt hfd i.1 k, hWJ (hP0_W k hk)⟩ : J) ∉ DJ :=
      fun h => (activeSet_mem_iff.mp (hP0_W k hk)).2 ((hDSD_mem _).mpr h)
    rcases (hfixL _ hND).mp hfx with ⟨s, hs, heq⟩ | ⟨O', hO', heq⟩
    · have hs_eq : s = P_s := Finset.mem_singleton.mp (hPs_eq ▸ hs); rw [hs_eq] at heq
      have h0 : fdPathAt hfd P_s 0 = P_s := fdPathAt_zero hfd hPs_W hPs_st
      exact hi_ne_Ps (fdPathAt_disjoint hfd hiW hiStart.2 hPs_W hPs_st hk (fdPathLen_pos hfd hPs_W hPs_st)
        (heq.trans h0.symm)).1
    · have hO'_eq : O' = O := Finset.mem_singleton.mp (hOC_eq ▸ hO'); rw [hO'_eq] at heq
      change fdPathAt hfd i.1 k = vO at heq
      have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
        (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
        (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
      obtain ⟨r0, _, hr0⟩ := Finset.mem_image.mp (himg.symm ▸ hvO_O)
      have hstep : ∀ n : ℕ, fdWalk (shiftArrow K {q} J F t) i.1 (k + n) =
          some (fO ⟨(r0.1 + n) % O.card, Nat.mod_lt _ (by omega)⟩) := by
        intro n; induction n with
        | zero => simpa [Nat.mod_eq_of_lt r0.2, hr0, heq] using fdPathAt_spec hfd hiW hiStart.2 hk
        | succ n ih =>
          rw [← Nat.add_assoc, fdWalk, ih, Option.bind_some]
          have hs_eq : finSucc (⟨(r0.1 + n) % O.card, Nat.mod_lt _ (by omega)⟩ : Fin O.card) =
              ⟨(r0.1 + (n + 1)) % O.card, Nat.mod_lt _ (by omega)⟩ := by ext; simp [finSucc, Nat.add_assoc]
          rw [← hs_eq]; exact (fdNext_eq_some hfd).mpr (hfOarr _)
      have hnone : fdWalk (shiftArrow K {q} J F t) i.1 len0 = none := by
        unfold len0 fdPathLen; rw [dif_pos ⟨hiW, hiStart.2⟩]
        exact Nat.find_spec (fdWalk_terminates hfd hiW hiStart.2)
      have hsm := hstep (len0 - k); rw [Nat.add_sub_of_le (le_of_lt hk), hnone] at hsm
      exact absurd hsm (by simp)
  have hP0_pair : ∀ k (hk : 2 * k + 1 < len0),
      mateL ⟨fdPathAt hfd i.1 (2 * k), hWJ (hP0_W (2 * k) (by omega))⟩ =
        ⟨fdPathAt hfd i.1 (2 * k + 1), hWJ (hP0_W (2 * k + 1) hk)⟩ ∧
      mateL ⟨fdPathAt hfd i.1 (2 * k + 1), hWJ (hP0_W (2 * k + 1) hk)⟩ =
        ⟨fdPathAt hfd i.1 (2 * k), hWJ (hP0_W (2 * k) (by omega))⟩ := by
    let mateW : (Fin d → ℝ) → (Fin d → ℝ) := fun x => if hx : x ∈ J then (mateL ⟨x, hx⟩).1 else x
    have hinvW : Function.Involutive mateW := fun x => by
      by_cases hx : x ∈ J
      · simp only [mateW, dif_pos hx, dif_pos (mateL ⟨x, hx⟩).2]; exact congrArg Subtype.val (hinvL ⟨x, hx⟩)
      · simp [mateW, hx]
    have hadjW : ∀ x, mateW x ≠ x → shiftArrow K {q} J F t x (mateW x) ∨ shiftArrow K {q} J F t (mateW x) x := by
      intro x hne; by_cases hx : x ∈ J
      · simp only [mateW, dif_pos hx] at hne ⊢; exact harrL ⟨x, hx⟩ (fun h => hne (congrArg Subtype.val h))
      · simp [mateW, hx] at hne
    have hp := fd_even_path_mate hfd hinvW hadjW hiW hiStart.2 hiEven
      (fun k hk => by simp only [mateW, dif_pos (hWJ (hP0_W k hk))]; exact fun h => hP0_nofix k hk (Subtype.ext h))
    intro k hk
    have h1 := (hp k hk).1; have h2 := (hp k hk).2
    simp only [mateW, dif_pos (hWJ (hP0_W (2 * k) (by omega))), dif_pos (hWJ (hP0_W (2 * k + 1) hk))] at h1 h2
    exact ⟨Subtype.ext h1, Subtype.ext h2⟩
  -- Induct on `k` to show every `v (2*k + 1)` is outside `SD ∪ U_O` and in an outward-matched component!
  have hP0_ind : ∀ k (hk : 2 * k + 1 < len0),
      ∃ (hN : (⟨fdPathAt hfd i.1 (2 * k + 1), hWJ (hP0_W (2 * k + 1) hk)⟩ : J) ∉ SD),
        Grem.connectedComponentMk ⟨⟨fdPathAt hfd i.1 (2 * k + 1), hWJ (hP0_W (2 * k + 1) hk)⟩, hN⟩ ≠ U_O ∧
        ∃ r ≤ k, ∃ (hr1 : 2 * r + 1 < len0) (hrN : (⟨fdPathAt hfd i.1 (2 * r + 1), hWJ (hP0_W (2 * r + 1) hr1)⟩ : J) ∉ SD),
          (⟨fdPathAt hfd i.1 (2 * r), hWJ (hP0_W (2 * r) (by omega))⟩ : J) ∈ SD ∧
          Grem.connectedComponentMk ⟨⟨fdPathAt hfd i.1 (2 * r + 1), hWJ (hP0_W (2 * r + 1) hr1)⟩, hrN⟩ =
            Grem.connectedComponentMk ⟨⟨fdPathAt hfd i.1 (2 * k + 1), hWJ (hP0_W (2 * k + 1) hk)⟩, hN⟩ := by
    intro k; induction k with
    | zero =>
      intro hk
      have h0eq : (⟨fdPathAt hfd i.1 0, hWJ (hP0_W 0 (by omega))⟩ : J) = i :=
        Subtype.ext (fdPathAt_zero hfd hiW hiStart.2)
      have h0SD : (⟨fdPathAt hfd i.1 0, hWJ (hP0_W 0 (by omega))⟩ : J) ∈ SD := h0eq.symm ▸ hiSD
      have h0ND : (⟨fdPathAt hfd i.1 0, hWJ (hP0_W 0 (by omega))⟩ : J) ∉ DJ := h0eq.symm ▸ hiND
      have h1NSD : (⟨fdPathAt hfd i.1 1, hWJ (hP0_W 1 hk)⟩ : J) ∉ SD := by
        rw [← (hP0_pair 0 hk).1]; exact (hMatL_SD _ h0SD h0ND).2
      have h1neUO : Grem.connectedComponentMk ⟨⟨fdPathAt hfd i.1 1, hWJ (hP0_W 1 hk)⟩, h1NSD⟩ ≠ U_O := by
        intro hcc
        have h := ((hExpL_prop ⟨vO, hvO_J⟩ hvO_ExpL hvO_NSD).2 ⟨⟨fdPathAt hfd i.1 1, hWJ (hP0_W 1 hk)⟩, h1NSD⟩ hcc).2
        rw [(hP0_pair 0 hk).2] at h; exact h h0SD
      exact ⟨h1NSD, h1neUO, 0, le_refl 0, hk, h1NSD, h0SD, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨hprevN, hprevUO, r, hrle, hr1, hrN, hrSD, hrcc⟩ := ih (by omega)
      by_cases h2SD : (⟨fdPathAt hfd i.1 (2 * (k + 1)), hWJ (hP0_W (2 * (k + 1)) (by omega))⟩ : J) ∈ SD
      · have h2ND : (⟨fdPathAt hfd i.1 (2 * (k + 1)), hWJ (hP0_W (2 * (k + 1)) (by omega))⟩ : J) ∉ DJ :=
          fun h => (activeSet_mem_iff.mp (hP0_W (2 * (k + 1)) (by omega))).2 ((hDSD_mem _).mpr h)
        have h3NSD : (⟨fdPathAt hfd i.1 (2 * (k + 1) + 1), hWJ (hP0_W (2 * (k + 1) + 1) hk)⟩ : J) ∉ SD := by
          rw [← (hP0_pair (k + 1) hk).1]; exact (hMatL_SD _ h2SD h2ND).2
        have h3neUO : Grem.connectedComponentMk ⟨⟨fdPathAt hfd i.1 (2 * (k + 1) + 1), hWJ (hP0_W (2 * (k + 1) + 1) hk)⟩, h3NSD⟩ ≠ U_O := by
          intro hcc
          have h := ((hExpL_prop ⟨vO, hvO_J⟩ hvO_ExpL hvO_NSD).2 ⟨⟨fdPathAt hfd i.1 (2 * (k + 1) + 1), hWJ (hP0_W (2 * (k + 1) + 1) hk)⟩, h3NSD⟩ hcc).2
          rw [(hP0_pair (k + 1) hk).2] at h; exact h h2SD
        exact ⟨h3NSD, h3neUO, k + 1, le_refl _, hk, h3NSD, h2SD, rfl⟩
      · have hadj12 : Grem.Adj ⟨⟨fdPathAt hfd i.1 (2 * k + 1), hWJ (hP0_W (2 * k + 1) (by omega))⟩, hprevN⟩
            ⟨⟨fdPathAt hfd i.1 (2 * (k + 1)), hWJ (hP0_W (2 * (k + 1)) (by omega))⟩, h2SD⟩ := by
          have harr := fdPathAt_adj hfd hiW hiStart.2 (show 2 * k + 1 + 1 < len0 by omega)
          have heq2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
          rw [heq2] at harr
          exact hH_to_J0 _ _ (hdg.2.2.2.2.2 t htF _ _ harr)
        have hcc12 : Grem.connectedComponentMk ⟨⟨fdPathAt hfd i.1 (2 * (k + 1)), hWJ (hP0_W (2 * (k + 1)) (by omega))⟩, h2SD⟩ =
            Grem.connectedComponentMk ⟨⟨fdPathAt hfd i.1 (2 * r + 1), hWJ (hP0_W (2 * r + 1) hr1)⟩, hrN⟩ :=
          (cc_adj hadj12).symm.trans hrcc.symm
        have h3NSD : (⟨fdPathAt hfd i.1 (2 * (k + 1) + 1), hWJ (hP0_W (2 * (k + 1) + 1) hk)⟩ : J) ∉ SD := by
          intro h3SD
          have heq_w := hSD_uniqL
            ⟨⟨fdPathAt hfd i.1 (2 * (k + 1)), hWJ (hP0_W (2 * (k + 1)) (by omega))⟩, h2SD⟩
            ⟨⟨fdPathAt hfd i.1 (2 * r + 1), hWJ (hP0_W (2 * r + 1) hr1)⟩, hrN⟩
            hcc12 (by rw [(hP0_pair (k + 1) hk).1]; exact h3SD) (by rw [(hP0_pair r hr1).2]; exact hrSD)
          have hval : fdPathAt hfd i.1 (2 * (k + 1)) = fdPathAt hfd i.1 (2 * r + 1) :=
            congrArg (fun z : {w : J // w ∉ SD} => z.1.1) heq_w
          have := (fdPathAt_disjoint hfd hiW hiStart.2 hiW hiStart.2 (by omega) hr1 hval).2
          omega
        have hadj23 : Grem.Adj ⟨⟨fdPathAt hfd i.1 (2 * (k + 1)), hWJ (hP0_W (2 * (k + 1)) (by omega))⟩, h2SD⟩
            ⟨⟨fdPathAt hfd i.1 (2 * (k + 1) + 1), hWJ (hP0_W (2 * (k + 1) + 1) hk)⟩, h3NSD⟩ :=
          hH_to_J0 _ _ (hdg.2.2.2.2.2 t htF _ _ (fdPathAt_adj hfd hiW hiStart.2 hk))
        have hcc3 : Grem.connectedComponentMk ⟨⟨fdPathAt hfd i.1 (2 * (k + 1) + 1), hWJ (hP0_W (2 * (k + 1) + 1) hk)⟩, h3NSD⟩ =
            Grem.connectedComponentMk ⟨⟨fdPathAt hfd i.1 (2 * r + 1), hWJ (hP0_W (2 * r + 1) hr1)⟩, hrN⟩ :=
          (cc_adj hadj23).symm.trans hcc12
        exact ⟨h3NSD, hcc3.symm ▸ hrcc.symm ▸ hprevUO, r, by omega, hr1, hrN, hrSD, hcc3.symm⟩
  -- Extract `e0 := fdPathEnd hfd i.1` from `hP0_ind` at `k = len0 / 2 - 1`!
  set e0 := fdPathEnd hfd i.1
  have hk_last : 2 * (len0 / 2 - 1) + 1 = len0 - 1 := by rcases hiEven with ⟨m, hm⟩; omega
  have hlast_lt : 2 * (len0 / 2 - 1) + 1 < len0 := by omega
  obtain ⟨he0_NSD', he0_neUO', _⟩ := hP0_ind (len0 / 2 - 1) hlast_lt
  have he0_W : e0 ∈ W := by change fdPathAt hfd i.1 (len0 - 1) ∈ W; rw [← hk_last]; exact hP0_W _ hlast_lt
  have he0_J : e0 ∈ J := hWJ he0_W
  have he0_eq_at : e0 = fdPathAt hfd i.1 (2 * (len0 / 2 - 1) + 1) := by
    show fdPathAt hfd i.1 (len0 - 1) = fdPathAt hfd i.1 (2 * (len0 / 2 - 1) + 1); rw [hk_last]
  have he0_NSD : (⟨e0, he0_J⟩ : J) ∉ SD := by
    have hsub : (⟨e0, he0_J⟩ : J) = ⟨fdPathAt hfd i.1 (2 * (len0 / 2 - 1) + 1), hWJ (hP0_W _ hlast_lt)⟩ :=
      Subtype.ext he0_eq_at
    rw [hsub]; exact he0_NSD'
  have he0_ne_UO : Grem.connectedComponentMk ⟨⟨e0, he0_J⟩, he0_NSD⟩ ≠ U_O := by
    have hsub : (⟨⟨e0, he0_J⟩, he0_NSD⟩ : {w : J // w ∉ SD}) =
        ⟨⟨fdPathAt hfd i.1 (2 * (len0 / 2 - 1) + 1), hWJ (hP0_W _ hlast_lt)⟩, he0_NSD'⟩ :=
      Subtype.ext (Subtype.ext he0_eq_at)
    rw [hsub]; exact he0_neUO'
  -- Apply `pivotal_good_net_bound` + `sparse_role_budget` with `UnchGood = {(P_s, true), (P_e, false), (e0, false)}`
  -- and `ExtraBlocked = {(i.1, true)}` (disjoint from `GoodRoles` since `i ∈ SD`!) → `5 + 1 + 3 = 9 ≤ 8`!
  let GoodVerts : Finset (Fin d → ℝ) := J.filter (fun x =>
    ∃ (hx : x ∈ J) (hxN : (⟨x, hx⟩ : J) ∉ SD), Grem.connectedComponentMk ⟨⟨x, hx⟩, hxN⟩ ≠ U_O)
  let GoodRoles := ((J ×ˢ ({false, true} : Finset Bool)).filter (fun r => hasRole K {q} J F t r)).filter
    (fun r => r.1 ∈ GoodVerts)
  let UnchGood : Finset (Role d) := {(P_s, true), (P_e, false), (e0, false)}
  have hPe_ne_e0 : P_e ≠ e0 := fun h =>
    hi_ne_Ps (fdPathAt_disjoint hfd hiW hiStart.2 hPs_W hPs_st (by omega)
      (by have := fdPathLen_pos hfd hPs_W hPs_st; omega) h.symm).1
  have hUnch_card : UnchGood.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp [hPe_ne_e0])]
  have hChg_mateL : ∀ e ∈ chargingArrows ρ, ρ.termS e = t →
      ∀ (h1 : e.2.2 ∈ J) (h2 : e.2.1 ∈ J),
        mateL ⟨e.2.2, h1⟩ = ⟨e.2.1, h2⟩ ∧ mateL ⟨e.2.1, h2⟩ = ⟨e.2.2, h1⟩ := by
    intro e heC het h1 h2
    have h2vt : isTwoVertexPath K {q} J F t e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
    have hsS : e.2.2 ∈ Starts := Finset.mem_filter.mpr ⟨h2vt.1.2.1, h2vt.2.1⟩
    have hlen2 := hChg_len2 e.2.2 (Finset.mem_filter.mpr ⟨hsS, e, heC, het, rfl⟩)
    have hend_eq : fdPathEnd hfd e.2.2 = e.2.1 := by
      have hspec := fdPathAt_spec hfd h2vt.1.2.1 h2vt.2.1 (k := 1) (by omega)
      have h1w : fdWalk (shiftArrow K {q} J F t) e.2.2 1 = some e.2.1 := by
        simp [fdWalk, (fdNext_eq_some hfd).mpr h2vt.1]
      simpa [fdPathEnd, hlen2] using Option.some.inj (hspec.symm.trans h1w)
    have ⟨hm1, hm2⟩ := h2mL e.2.2 hsS hlen2 h1 (hend_eq.symm ▸ h2)
    simpa [hend_eq] using And.intro hm1 hm2
  have hnet := pivotal_good_net_bound hd hK hJ hq hqJ hTFJ hF hs.1 ρ htF SD
    (fun x hx => by
      simp only [SD, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with ((hB | (rfl | rfl)) | hXD)
      · exact Or.inl hB
      · exact Or.inr (Or.inl huD)
      · exact Or.inr (Or.inl hvD)
      · exact Or.inr (Or.inr (hXDX hXD)))
    (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    (fun x hx => hDJ_sub ((hDSD_mem x).mp hx))
    U_O
    (fun e heC het h1 h2 ⟨h1SD, h2SD⟩ => by
      have h1ND : (⟨e.2.2, h1⟩ : J) ∉ DJ := fun h =>
        (activeSet_mem_iff.mp (het ▸ (Finset.mem_filter.mp heC).2).1.2.1).2 ((hDSD_mem _).mpr h)
      have hnot := (hMatL_SD ⟨e.2.2, h1⟩ h1SD h1ND).2
      rw [(hChg_mateL e heC het h1 h2).1] at hnot; exact hnot h2SD)
    (fun e heC het h1 h2 h1SD h2NSD hcc => by
      have h := ((hExpL_prop ⟨vO, hvO_J⟩ hvO_ExpL hvO_NSD).2 ⟨⟨e.2.1, h2⟩, h2NSD⟩ hcc).2
      rw [(hChg_mateL e heC het h1 h2).2] at h; exact h h1SD)
    (fun e heC het h1 h2 h2SD h1NSD hcc => by
      have h := ((hExpL_prop ⟨vO, hvO_J⟩ hvO_ExpL hvO_NSD).2 ⟨⟨e.2.2, h1⟩, h1NSD⟩ hcc).2
      rw [(hChg_mateL e heC het h1 h2).1] at h; exact h h2SD)
    UnchGood
    (fun r hr => by
      rcases Finset.mem_insert.mp hr with rfl | hr1
      · refine ⟨⟨hPs_J, Or.inr ⟨hPs_W, hPs_st⟩⟩, ⟨hPs_J, hPs_NSD, hPs_ne_UO⟩, ?_⟩
        rintro ⟨e, heC, het, ⟨_, hEq⟩ | ⟨hF', _⟩⟩
        · exact Finset.disjoint_left.mp hOdd_disj_Chg hPs_mem (Finset.mem_filter.mpr ⟨hPs_S, e, heC, het, hEq.symm⟩)
        · exact Bool.noConfusion hF'
      · rcases Finset.mem_insert.mp hr1 with rfl | hr2
        · refine ⟨⟨hPe_J, Or.inr ⟨hPe_W, fdPathAt_end hfd hPs_W hPs_st⟩⟩, ⟨hPe_J, hPe_NSD, hPe_ne_UO⟩, ?_⟩
          rintro ⟨e, heC, het, ⟨hT', _⟩ | ⟨_, hEq⟩⟩
          · exact Bool.noConfusion hT'
          · have h2vt : isTwoVertexPath K {q} J F t e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
            have he22S : e.2.2 ∈ Starts := Finset.mem_filter.mpr ⟨h2vt.1.2.1, h2vt.2.1⟩
            have he22C : e.2.2 ∈ ChgStarts := Finset.mem_filter.mpr ⟨he22S, e, heC, het, rfl⟩
            have hlen2 := hChg_len2 e.2.2 he22C
            have hend2 : fdPathEnd hfd e.2.2 = e.2.1 := by
              have hspec := fdPathAt_spec hfd h2vt.1.2.1 h2vt.2.1 (k := 1) (by omega)
              have h1w : fdWalk (shiftArrow K {q} J F t) e.2.2 1 = some e.2.1 := by
                simp [fdWalk, (fdNext_eq_some hfd).mpr h2vt.1]
              simpa [fdPathEnd, hlen2] using Option.some.inj (hspec.symm.trans h1w)
            have hEqS := (fdPathAt_disjoint hfd hPs_W hPs_st h2vt.1.2.1 h2vt.2.1
              (by have := fdPathLen_pos hfd hPs_W hPs_st; omega) (by omega) (hEq.trans hend2.symm)).1
            exact Finset.disjoint_left.mp hOdd_disj_Chg (hEqS ▸ hPs_mem) he22C
        · rw [Finset.mem_singleton.mp hr2]
          refine ⟨⟨he0_J, Or.inr ⟨he0_W, fdPathAt_end hfd hiW hiStart.2⟩⟩, ⟨he0_J, he0_NSD, he0_ne_UO⟩, ?_⟩
          rintro ⟨e, heC, het, ⟨hT', _⟩ | ⟨_, hEq⟩⟩
          · exact Bool.noConfusion hT'
          · have h2vt : isTwoVertexPath K {q} J F t e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
            have he22S : e.2.2 ∈ Starts := Finset.mem_filter.mpr ⟨h2vt.1.2.1, h2vt.2.1⟩
            have he22C : e.2.2 ∈ ChgStarts := Finset.mem_filter.mpr ⟨he22S, e, heC, het, rfl⟩
            have hlen2 := hChg_len2 e.2.2 he22C
            have hend2 : fdPathEnd hfd e.2.2 = e.2.1 := by
              have hspec := fdPathAt_spec hfd h2vt.1.2.1 h2vt.2.1 (k := 1) (by omega)
              have h1w : fdWalk (shiftArrow K {q} J F t) e.2.2 1 = some e.2.1 := by
                simp [fdWalk, (fdNext_eq_some hfd).mpr h2vt.1]
              simpa [fdPathEnd, hlen2] using Option.some.inj (hspec.symm.trans h1w)
            have hEqS := (fdPathAt_disjoint hfd hiW hiStart.2 h2vt.1.2.1 h2vt.2.1
              (by omega) (by omega) (hEq.trans hend2.symm)).1
            exact hiNC (hEqS ▸ he22C))
  have hO_cc_UO : ∀ x ∈ O, ∀ (hxJ : x ∈ J) (hxN : (⟨x, hxJ⟩ : J) ∉ SD),
      Grem.connectedComponentMk ⟨⟨x, hxJ⟩, hxN⟩ = U_O := by
    have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
      (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
      (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
    have hstep : ∀ r : Fin O.card,
        Grem.connectedComponentMk ⟨⟨fO r, hWJ (hOW (hfOO r))⟩, hO_avoid (fO r) (hfOO r) _⟩ =
        Grem.connectedComponentMk ⟨⟨fO (finSucc r), hWJ (hOW (hfOO (finSucc r)))⟩, hO_avoid _ (hfOO _) _⟩ :=
      fun r => cc_adj (hH_to_J0 _ _ (hdg.2.2.2.2.2 t htF _ _ (hfOarr r)))
    have h0 : ∀ n : ℕ, (hn : n < O.card) →
        Grem.connectedComponentMk ⟨⟨fO ⟨0, by omega⟩, hWJ (hOW (hfOO _))⟩, hO_avoid _ (hfOO _) _⟩ =
        Grem.connectedComponentMk ⟨⟨fO ⟨n, hn⟩, hWJ (hOW (hfOO _))⟩, hO_avoid _ (hfOO _) _⟩ := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        have hs_eq : finSucc (⟨n, by omega⟩ : Fin O.card) = ⟨n + 1, hn⟩ := by
          ext; simp [finSucc, Nat.mod_eq_of_lt hn]
        exact (ih (by omega)).trans (hs_eq ▸ hstep ⟨n, by omega⟩)
    obtain ⟨rv, _, hrv⟩ := Finset.mem_image.mp (himg.symm ▸ hvO_O)
    intro x hxO hxJ hxN
    obtain ⟨rx, _, hrx⟩ := Finset.mem_image.mp (himg.symm ▸ hxO)
    have h1 := (h0 rx.1 rx.2).symm.trans (h0 rv.1 rv.2)
    have he1 : (⟨⟨fO rx, hWJ (hOW (hfOO rx))⟩, hO_avoid (fO rx) (hfOO rx) _⟩ : {w : J // w ∉ SD}) = ⟨⟨x, hxJ⟩, hxN⟩ :=
      Subtype.ext (Subtype.ext hrx)
    have he2 : (⟨⟨fO rv, hWJ (hOW (hfOO rv))⟩, hO_avoid (fO rv) (hfOO rv) _⟩ : {w : J // w ∉ SD}) = ⟨⟨vO, hvO_J⟩, hvO_NSD⟩ :=
      Subtype.ext (Subtype.ext hrv)
    show Grem.connectedComponentMk ⟨⟨x, hxJ⟩, hxN⟩ = Grem.connectedComponentMk ⟨⟨vO, hvO_J⟩, hvO_NSD⟩
    rw [← he1, ← he2]; exact h1
  have hGood_disj_ext : ∀ e ∈ selectedArrows K q J F B X, e.1 = t →
      ¬ isTwoVertexPath K {q} J F (ρ.termS e) e.2.2 e.2.1 → ρ.extRole e ∉ GoodRoles := by
    intro e heS het henc hrG
    obtain ⟨_, _, _, k, f, r₀, hfcyc, hfarr, he1, he2, _⟩ := Finset.mem_filter.mp heS
    obtain ⟨O', hO'L, hO'mem⟩ := hOCall k (fun r => (f r).1) hfcyc.1 hfcyc.2.1
      (fun r₁ r₂ h => hfcyc.2.2.1 (Subtype.ext h)) (fun r => het ▸ hfarr r)
    have hO'eq : O' = O := Finset.mem_singleton.mp (hOC_eq ▸ hO'L)
    have he1O : e.2.1 ∈ O := hO'eq ▸ (he1 ▸ hO'mem r₀)
    have he2O : e.2.2 ∈ O := hO'eq ▸ (he2 ▸ hO'mem (finSucc r₀))
    obtain ⟨_, hrJ, hrN, hrU⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hrG).2
    have hex := ρ.ext_spec e heS henc
    cases hrb : (ρ.extRole e).2
    · simp only [hrb, ↓reduceIte] at hex
      have hH : (unblockedGraph K {q} J).Adj ⟨(ρ.extRole e).1, hrJ⟩ ⟨e.2.2, hWJ (hOW he2O)⟩ :=
        ⟨hex.2.2.2.2.2.1, hex.2.2.2.2.2.2.1⟩
      have hadjG : Grem.Adj ⟨⟨(ρ.extRole e).1, hrJ⟩, hrN⟩ ⟨⟨e.2.2, hWJ (hOW he2O)⟩, hO_avoid e.2.2 he2O _⟩ :=
        hH_to_J0 _ _ hH
      exact hrU ((cc_adj hadjG).trans (hO_cc_UO e.2.2 he2O _ _))
    · simp only [hrb, Bool.true_eq_false, ↓reduceIte] at hex
      have hH : (unblockedGraph K {q} J).Adj ⟨e.2.1, hWJ (hOW he1O)⟩ ⟨(ρ.extRole e).1, hrJ⟩ :=
        ⟨hex.2.2.2.2.2.1, hex.2.2.2.2.2.2.1⟩
      have hadjG : Grem.Adj ⟨⟨e.2.1, hWJ (hOW he1O)⟩, hO_avoid e.2.1 he1O _⟩ ⟨⟨(ρ.extRole e).1, hrJ⟩, hrN⟩ :=
        hH_to_J0 _ _ hH
      exact hrU ((cc_adj hadjG).symm.trans (hO_cc_UO e.2.1 he1O _ _))
  have hbud := sparse_role_budget hd hK hJ hq hqJ hTFJ hF
    (fun e he => selected_selectable e he) ρ htF GoodRoles {(i.1, true)}
    (Finset.filter_subset _ _)
    (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨i.2, by simp⟩, i.2, Or.inr hiStart⟩))
    hGood_disj_ext
    (fun e heS het henc hr => hiNotExt e heS het henc (Finset.mem_singleton.mp hr))
    (Finset.disjoint_singleton_left.mpr fun hG => by
      obtain ⟨_, hrJ, hrN, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hG).2
      have hEq : (⟨i.1, hrJ⟩ : J) = i := Subtype.ext rfl
      exact hrN (by rwa [hEq]))
    (fun e heC het => ⟨fun _ _ _ h => by simp at h,
      fun z hza hbz h => hiNotSupp e heC het z hza hbz (congrArg Prod.fst (Finset.mem_singleton.mp h))⟩)
    3 (hUnch_card ▸ hnet)
  rw [Finset.card_singleton] at hbud
  change St.card + 1 + 3 ≤ sent ρ t + 2 * (D.card + uncharged ρ t) at hbud
  omega

/-- Zero-origin data for Case C (`B = X = ∅`, `useLJ = true`): an input `s ∈ F` with
`gain ρ s = 0` and `1 ≤ sent ρ s`. -/
private structure ZeroOrigin (K : Set (Fin d → ℝ)) (q : Fin d → ℝ) (J : Finset (Fin d → ℝ)) where
  F : Finset (Fin d → ℝ)
  hF : (F : Set (Fin d → ℝ)) ⊆ interior K
  ρ : RolesAssignment K {q} J F (selectedArrows K q J F ∅ ∅)
  s : Fin d → ℝ
  hsF : s ∈ F
  hgain : gain ρ s = 0
  hsent : 1 ≤ sent ρ s

set_option maxHeartbeats 1600000 in
/-- Complete structural decomposition + one-step double-counting lemmas at any `ZeroOrigin`. -/
private lemma zero_origin_structure (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {J : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hJ : (J : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqJ : q ∉ J)
    (hTF : IsTriangleFree (compatGraph K J))
    (hEven : Even J.card)
    (hs : IsSparseBarrier K q J true ∅ ∅)
    (Z : ZeroOrigin K q J) :
    let H := unblockedGraph K {q} J
    let L := supportedUnblockedGraph K q J
    let D := inactiveSet K {q} J Z.s
    let DJ : Finset J := Finset.univ.filter (fun x : J => x.1 ∈ D)
    let Grem := L.induce {w : J | w ∉ DJ}
    let St := (selectedArrows K q J Z.F ∅ ∅).filter (fun e => e.1 = Z.s)
    let StExt := St.filter (fun e => ¬ isTwoVertexPath K {q} J Z.F (Z.ρ.termS e) e.2.2 e.2.1)
    ∃ (u v : J) (Pcyc : Finset J) (f : Fin 5 → J) (U_Pcyc U_P : Grem.ConnectedComponent) (mate : J → J),
      u ≠ v ∧ DJ = {u, v} ∧ IsSupportedPair K q u.1 v.1 ∧
      uncharged Z.ρ Z.s = 1 ∧ sent Z.ρ Z.s = 1 ∧ St.card = 5 ∧ StExt.card = 4 ∧
      Function.Injective f ∧ Pcyc = Finset.univ.image f ∧
      (∀ r : Fin 5, shiftArrow K {q} J Z.F Z.s (f r).1 (f (finSucc r)).1) ∧
      (∀ e ∈ St, ∃ r : Fin 5, e.2.1 = (f r).1 ∧ e.2.2 = (f (finSucc r)).1) ∧
      (∀ x ∈ Pcyc, x ∉ DJ) ∧
      (∀ x ∈ Pcyc, ∀ hxN : x ∉ DJ, Grem.connectedComponentMk ⟨x, hxN⟩ = U_Pcyc) ∧
      U_Pcyc ≠ U_P ∧
      Odd U_Pcyc.supp.ncard ∧ Odd U_P.supp.ncard ∧
      (∀ c : Grem.ConnectedComponent, Odd c.supp.ncard → c = U_Pcyc ∨ c = U_P) ∧
      -- Involution matching properties (for `A_0 \ Pcyc'` parity in Claim!)
      Function.Involutive mate ∧ (∀ x ∈ DJ, mate x = x) ∧
      (∀ x : J, mate x ≠ x → H.Adj x (mate x)) ∧
      (∀ x : J, ∀ hx : x ∉ DJ, mate x = x → x ∈ Pcyc ∨ Grem.connectedComponentMk ⟨x, hx⟩ = U_P) ∧
      (∀ x ∈ Pcyc, mate x ∈ Pcyc) ∧
      -- (a) Boundary-cap inequality for any `L`-component `A` of `L - D0` disjoint from `DJ` meeting `Pcyc`:
      (∀ (D0 A : Finset J),
        Disjoint A D0 →
        (∀ a ∈ A, ∀ b : J, L.Adj a b → b ∈ A ∨ b ∈ D0) →
        Disjoint DJ A →
        (∀ a ∈ A, ∀ haN : a ∉ DJ, Grem.connectedComponentMk ⟨a, haN⟩ = U_Pcyc) →
        Pcyc ⊆ A ∪ D0 →
        (StExt.filter (fun e => (Z.ρ.extRole e).1 ∉ (A ∪ D0).image Subtype.val)).card +
          ∑ w ∈ D0, (if w ∈ DJ then (if (∀ a ∈ A, ¬ H.Adj w a) ∧ Pcyc ⊆ A then 0 else 2)
            else if w ∈ Pcyc then 0 else 1) ≥ 4) ∧
      -- (b) Strict slack contradiction for `y ∈ DJ` not extended by `StExt` and only suppressed from outside `U_Pcyc`:
      (∀ y ∈ DJ,
        (∀ e ∈ StExt, Z.ρ.extRole e ≠ (y.1, false)) →
        (∀ e ∈ chargingArrows Z.ρ, Z.ρ.termS e = Z.s → y.1 ≠ e.2.2 →
          shiftArrow K {q} J Z.F e.1 y.1 e.2.1 →
          ∃ (haJ : e.2.1 ∈ J) (haN : (⟨e.2.1, haJ⟩ : J) ∉ DJ),
            Grem.connectedComponentMk ⟨⟨e.2.1, haJ⟩, haN⟩ ≠ U_Pcyc) →
        False) := by
  classical
  have hQ : (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K := by simpa using hq
  have hdis : Disjoint ({q} : Finset (Fin d → ℝ)) J := by simp [hqJ]
  have hdg := lemma_midpoint_digraph hd hK hQ hJ hdis hTF Z.hF
  let H := unblockedGraph K {q} J
  let L := supportedUnblockedGraph K q J
  let W := activeSet K {q} J Z.s
  let D := inactiveSet K {q} J Z.s
  let DJ : Finset J := Finset.univ.filter (fun x : J => x.1 ∈ D)
  let Grem := L.induce {w : J | w ∉ DJ}
  let St := (selectedArrows K q J Z.F ∅ ∅).filter (fun e => e.1 = Z.s)
  let StChg := St.filter (fun e => isTwoVertexPath K {q} J Z.F (Z.ρ.termS e) e.2.2 e.2.1)
  let StExt := St.filter (fun e => ¬ isTwoVertexPath K {q} J Z.F (Z.ρ.termS e) e.2.2 e.2.1)
  have hWJ : W ⊆ J := fun x hx => (activeSet_mem_iff.mp hx).1
  have hH_to_L : ∀ x y : J, H.Adj x y → L.Adj x y := fun x y hxy =>
    Or.inl ⟨hxy.1, hxy.2 q (Finset.mem_singleton_self q)⟩
  have hfd : FuncDigraph W (shiftArrow K {q} J Z.F Z.s) :=
    ⟨fun _ _ h => h.2.1, fun _ _ h => h.1, fun _ h => h.2.2.1 rfl,
     hdg.2.2.2.1 Z.s Z.hsF, hdg.2.2.2.2.1 Z.s Z.hsF⟩
  -- Arithmetic from `gain = 0`, `1 ≤ sent`, `D.card ≤ 2`
  have hD_le2 : D.card ≤ 2 := inactive_le_two hTF q Z.s
  have hbal : D.card ≤ uncharged Z.ρ Z.s + sent Z.ρ Z.s :=
    sparse_pointwise_balance hd hK hJ hq hqJ hTF hEven Z.hF hs Z.ρ Z.s Z.hsF
  have hg0 : uncharged Z.ρ Z.s + sent Z.ρ Z.s - D.card = 0 := Z.hgain
  have hsent_ge1 : 1 ≤ sent Z.ρ Z.s := Z.hsent
  have hSt_ge_sent : sent Z.ρ Z.s ≤ St.card := by
    have : StChg.card = sent Z.ρ Z.s := by
      unfold sent chargingArrows; congr 1; ext e; simp [StChg, St]; tauto
    rw [← this]; exact Finset.card_le_card (Finset.filter_subset _ _)
  -- Since `1 ≤ sent ≤ St.card`, `D.Nonempty` (selectedArrows requires `(inactiveSet).Nonempty`)
  have hDne : D.Nonempty := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < St.card)
    have heS := (Finset.mem_filter.mp he).1; have het := (Finset.mem_filter.mp he).2
    change (inactiveSet K {q} J Z.s).Nonempty
    rw [← het]; exact (Finset.mem_filter.mp heS).2.2.1
  -- General role bound `St.card ≤ sent + 2 * (D.card + uncharged)`
  have hroles : St.card ≤ sent Z.ρ Z.s + 2 * (D.card + uncharged Z.ρ Z.s) := by
    have hb := sparse_role_budget hd hK hJ hq hqJ hTF Z.hF
      (fun e he => selected_selectable e he) Z.ρ Z.hsF ∅ ∅
      (Finset.empty_subset _) (Finset.empty_subset _)
      (fun _ _ _ _ => Finset.notMem_empty _) (fun _ _ _ _ => Finset.notMem_empty _)
      (Finset.disjoint_empty_left _) (fun _ _ _ => ⟨fun _ _ _ => Finset.notMem_empty _,
        fun _ _ _ => Finset.notMem_empty _⟩) 0 (by simp)
    simpa [St, D] using hb
  -- Every arrow in `St` lies on an odd cycle of length `≥ 5`, so `5 ≤ St.card`!
  have hSt_ge5 : 5 ≤ St.card := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < St.card)
    have heS := (Finset.mem_filter.mp he).1; have het := (Finset.mem_filter.mp he).2
    obtain ⟨_, _, _, k, f, r₀, hfcyc, hfarr, _, _, _⟩ := Finset.mem_filter.mp heS
    have hk5 := odd_cycle_length_five hTF hfcyc
    let O := Finset.univ.image (fun r => (f r).1)
    have hOcard : O.card = k := by
      rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => hfcyc.2.2.1 (Subtype.ext h)), Finset.card_univ, Fintype.card_fin]
    have hOge3 : 3 ≤ O.card := by omega
    let f' : Fin O.card → Fin d → ℝ := fun r => (f (Fin.cast hOcard r)).1
    have hf'inj : Function.Injective f' := fun r₁ r₂ h => by
      have := hfcyc.2.2.1 (Subtype.ext h)
      exact Fin.ext (by simpa using congrArg Fin.val this)
    have h5 := (oddCyc_selected_card hs Z.hsF hDne (hdg.2.2.2.2.2 Z.s Z.hsF)
      (fun x hx => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx; exact (f r).2)
      (hOcard ▸ hfcyc.1) hOge3 hf'inj
      (fun r => Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun r => by
        have h := hfarr (Fin.cast hOcard r)
        rw [het] at h
        convert h using 2; simp [f', finSucc, hOcard])).2 (fun _ h => Finset.notMem_empty _ h)
    exact h5.trans (Finset.card_le_card (Finset.filter_subset _ _))
  -- Rule out `D.card = 1` (forces `uncharged = 0, sent = 1`, `St.card ≤ 3`, contradicting `5 ≤ St.card`!)
  -- and `D.card = 2, uncharged = 0, sent = 2` (gives `10 ≤ St.card ≤ 6` via `sparse_role_estimates`!)
  have hD2 : D.card = 2 := by
    by_contra hne
    have hD1 : D.card = 1 := by have := Finset.card_pos.mpr hDne; omega
    omega
  have hunch1 : uncharged Z.ρ Z.s = 1 := by
    by_contra hne
    have hg0' : uncharged Z.ρ Z.s = 0 := by omega
    have hsent2 : sent Z.ρ Z.s = 2 := by omega
    have hdef : uncharged Z.ρ Z.s < (inactiveSet K {q} J Z.s).card := by change uncharged Z.ρ Z.s < D.card; omega
    have hest := sparse_role_estimates hd hK hJ hq hqJ hTF hEven Z.hF hs Z.ρ Z.s Z.hsF hdef
    rcases hest.2.2 hD2 (by omega) with h10 | ⟨h1, _⟩
    · change 10 ≤ St.card at h10; omega
    · omega
  have hsent1 : sent Z.ρ Z.s = 1 := by omega
  -- Extract `D = {u, v}` and build `mateL`, `mateR`, `OddCyc = {O}`, `P_s`, `P_e`
  obtain ⟨u0, v0, huv0, hDuv⟩ := Finset.card_eq_two.mp hD2
  have huD : u0 ∈ D := hDuv ▸ Finset.mem_insert_self u0 {v0}
  have hvD : v0 ∈ D := hDuv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v0)
  have huJ : u0 ∈ J := (inactive_light huD).1; have hvJ : v0 ∈ J := (inactive_light hvD).1
  let u : J := ⟨u0, huJ⟩; let v : J := ⟨v0, hvJ⟩
  have huv : u ≠ v := fun h => huv0 (congrArg Subtype.val h)
  have hDJ_eq : DJ = {u, v} := by
    ext x; simp only [DJ, Finset.mem_filter, Finset.mem_univ, true_and, hDuv, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.imp Subtype.ext Subtype.ext, fun h => h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
  have hDJ_card : DJ.card = 2 := hDJ_eq ▸ Finset.card_pair huv
  have hsup : IsSupportedPair K q u.1 v.1 := inactive_supported_pair hq (Z.hF Z.hsF) huD hvD huv0
  obtain ⟨XD, hXDX, hSD_bound⟩ := hs.2.1 u v hsup
  have hXD_emp : XD = ∅ := Finset.subset_empty.mp hXDX
  have hDJ_le_odd : 2 ≤ oddComponentsCount Grem := by
    dsimp only at hSD_bound; rw [hXD_emp] at hSD_bound
    rw [← hDJ_card]; convert hSD_bound using 1
    · congr 1; ext x; simp [hDJ_eq]
    · exact oddComponentsCount_induce_congr (by ext x; simp [hDJ_eq])
  let Starts := fdStarts W (shiftArrow K {q} J Z.F Z.s)
  let OddStarts := Starts.filter (fun x => Odd (fdPathLen hfd x))
  let ChgStarts := Starts.filter (fun x => ∃ e ∈ chargingArrows Z.ρ, Z.ρ.termS e = Z.s ∧ e.2.2 = x)
  have hStarts_card : Starts.card = numDirectedPaths K {q} J Z.F Z.s := by
    unfold numDirectedPaths; congr 1; ext x; constructor
    · intro h; have hm := Finset.mem_filter.mp h; exact Finset.mem_filter.mpr ⟨hm.1, hm.1, hm.2⟩
    · intro h; have hm := Finset.mem_filter.mp h; exact Finset.mem_filter.mpr ⟨hm.1, hm.2.2⟩
  have hChg_card : ChgStarts.card = received Z.ρ Z.s := by
    symm; refine Finset.card_bij (fun e _ => e.2.2) ?_ ?_ ?_
    · intro e he; obtain ⟨heC, het⟩ := Finset.mem_filter.mp he
      have h2vt : isTwoVertexPath K {q} J Z.F Z.s e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h2vt.1.2.1, h2vt.2.1⟩, e, heC, het, rfl⟩
    · intro e₁ h1 e₂ h2 hbeq
      obtain ⟨h1C, h1t⟩ := Finset.mem_filter.mp h1; obtain ⟨h2C, h2t⟩ := Finset.mem_filter.mp h2
      obtain ⟨h1S, h12v⟩ := Finset.mem_filter.mp h1C; obtain ⟨h2S, h22v⟩ := Finset.mem_filter.mp h2C
      have haeq := hdg.2.2.2.2.1 Z.s Z.hsF e₁.2.2 _ _ (h1t ▸ h12v).1 (hbeq ▸ (h2t ▸ h22v).1)
      exact Z.ρ.charge_inj e₁ h1S e₂ h2S h12v h22v (h1t.trans h2t.symm) hbeq haeq
    · intro x hx; obtain ⟨_, e, heC, het, rfl⟩ := Finset.mem_filter.mp hx
      exact ⟨e, Finset.mem_filter.mpr ⟨heC, het⟩, rfl⟩
  have hChg_len2 : ∀ x ∈ ChgStarts, fdPathLen hfd x = 2 := by
    intro x hx; obtain ⟨hxS, e, heC, het, rfl⟩ := Finset.mem_filter.mp hx
    have h2vt : isTwoVertexPath K {q} J Z.F Z.s e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
    have ⟨hxW, hst⟩ := Finset.mem_filter.mp hxS
    have h1w : fdWalk (shiftArrow K {q} J Z.F Z.s) e.2.2 1 = some e.2.1 := by simp [fdWalk, (fdNext_eq_some hfd).mpr h2vt.1]
    have h2w : fdWalk (shiftArrow K {q} J Z.F Z.s) e.2.2 2 = none := by
      change (fdWalk (shiftArrow K {q} J Z.F Z.s) e.2.2 1).bind (fdNext (shiftArrow K {q} J Z.F Z.s)) = none
      rw [h1w, Option.bind_some]; unfold fdNext; rw [dif_neg (by push_neg; exact h2vt.2.2)]
    unfold fdPathLen; rw [dif_pos ⟨hxW, hst⟩]
    apply le_antisymm (Nat.find_min' (fdWalk_terminates hfd hxW hst) h2w)
    by_contra hlt'; push_neg at hlt'
    have h0' := fdWalk_none_mono (show Nat.find (fdWalk_terminates hfd hxW hst) ≤ 1 by omega)
      (Nat.find_spec (fdWalk_terminates hfd hxW hst))
    rw [h0'] at h1w; exact absurd h1w (by simp)
  have hOdd_disj_Chg : Disjoint OddStarts ChgStarts := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have hodd := (Finset.mem_filter.mp h1).2; rw [hChg_len2 x h2] at hodd
    exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ hodd
  have hOdd_le1 : OddStarts.card ≤ 1 := by
    have hle := (Finset.card_union_of_disjoint hOdd_disj_Chg).symm ▸
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    rw [hStarts_card, hChg_card] at hle; unfold uncharged at hunch1; omega
  let pick0 : Finset (Fin d → ℝ) → Fin d → ℝ := fun O => if h : O.Nonempty then Classical.choose h else 0
  have hpick0 : ∀ O : Finset (Fin d → ℝ), O.Nonempty → pick0 O ∈ O := fun O hO => by
    simp only [pick0, dif_pos hO]; exact Classical.choose_spec hO
  have hmatch_for : ∀ (fl : (Fin d → ℝ) → Bool),
      ∃ (OddCyc : Finset (Finset (Fin d → ℝ))) (mateJ : J → J),
        (∀ O ∈ OddCyc, O ⊆ W ∧ Odd O.card ∧ 3 ≤ O.card ∧
          ∃ (f : Fin O.card → Fin d → ℝ), Function.Injective f ∧
            (∀ r, f r ∈ O) ∧ (∀ r, shiftArrow K {q} J Z.F Z.s (f r) (f (finSucc r)))) ∧
        (∀ O₁ ∈ OddCyc, ∀ O₂ ∈ OddCyc, O₁ ≠ O₂ → Disjoint O₁ O₂) ∧
        (∀ (k : ℕ) (f : Fin k → Fin d → ℝ), Odd k → 3 ≤ k → Function.Injective f →
          (∀ r, shiftArrow K {q} J Z.F Z.s (f r) (f (finSucc r))) → ∃ O ∈ OddCyc, ∀ r, f r ∈ O) ∧
        Function.Involutive mateJ ∧
        (∀ x ∈ DJ, mateJ x = x) ∧
        (∀ x, mateJ x ≠ x → H.Adj x (mateJ x)) ∧
        (∀ x, mateJ x ≠ x → shiftArrow K {q} J Z.F Z.s x.1 (mateJ x).1 ∨ shiftArrow K {q} J Z.F Z.s (mateJ x).1 x.1) ∧
        (∀ x ∈ Starts, fdPathLen hfd x = 2 →
          ∀ (hsJ : x ∈ J) (heJ : fdPathEnd hfd x ∈ J),
            mateJ ⟨x, hsJ⟩ = ⟨fdPathEnd hfd x, heJ⟩ ∧ mateJ ⟨fdPathEnd hfd x, heJ⟩ = ⟨x, hsJ⟩) ∧
        (∀ x : J, x ∉ DJ → (mateJ x = x ↔
          (∃ a ∈ OddStarts, x.1 = if fl a then fdPathEnd hfd a else a) ∨
          (∃ O ∈ OddCyc, x.1 = pick0 O))) := by
    intro fl
    obtain ⟨OddCyc, mate, hOC, hOCdisj, _, hOCall, hinv, hfixOut, hadjM, h2match, hfixW⟩ :=
      fd_involution_matching hfd fl pick0 hpick0
    have hmateJ_mem : ∀ x : J, mate x.1 ∈ J := fun x => by
      by_cases hxW : x.1 ∈ W
      · by_cases hfx : mate x.1 = x.1
        · rw [hfx]; exact x.2
        · rcases hadjM x.1 hfx with h1 | h2
          · exact hWJ (hfd.mem_right _ _ h1)
          · exact hWJ (hfd.mem_left _ _ h2)
      · rw [hfixOut x.1 hxW]; exact x.2
    let mateJ : J → J := fun x => ⟨mate x.1, hmateJ_mem x⟩
    refine ⟨OddCyc, mateJ, hOC, hOCdisj, hOCall, fun x => Subtype.ext (hinv x.1), ?_, ?_, ?_, ?_, ?_⟩
    · intro x hxD; exact Subtype.ext (hfixOut x.1 fun h => (activeSet_mem_iff.mp h).2 (Finset.mem_filter.mp hxD).2)
    · intro x hne
      have hne1 : mate x.1 ≠ x.1 := fun h => hne (Subtype.ext h)
      rcases hadjM x.1 hne1 with h1 | h2
      · exact hdg.2.2.2.2.2 Z.s Z.hsF x.1 (mate x.1) h1
      · exact SimpleGraph.Adj.symm (G := H) (hdg.2.2.2.2.2 Z.s Z.hsF (mate x.1) x.1 h2)
    · intro x hne; exact hadjM x.1 (fun h => hne (Subtype.ext h))
    · intro x hx hlen hsJ heJ
      have ⟨h1, h2⟩ := h2match x hx hlen; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
    · intro x hxND
      have hxW : x.1 ∈ W := activeSet_mem_iff.mpr ⟨x.2, fun h => hxND (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
      constructor
      · intro hfx
        rcases (hfixW x.1 hxW).mp (congrArg Subtype.val hfx) with ⟨a, ha, hodd, heq⟩ | ⟨O, hO, heq⟩
        · exact Or.inl ⟨a, Finset.mem_filter.mpr ⟨ha, hodd⟩, heq⟩
        · exact Or.inr ⟨O, hO, heq⟩
      · rintro (⟨a, ha, heq⟩ | ⟨O, hO, heq⟩)
        · exact Subtype.ext ((hfixW x.1 hxW).mpr (Or.inl ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2, heq⟩))
        · exact Subtype.ext ((hfixW x.1 hxW).mpr (Or.inr ⟨O, hO, heq⟩))
  obtain ⟨OddCyc, mateL, hOC, hOCdisj, hOCall, hinvL, hDfixL, hadjL, harrL, h2mL, hfixL⟩ :=
    hmatch_for (fun _ => false)
  -- `OddCyc.card ≤ 1` (since `St.card ≤ 7`, two odd cycles would give `10 ≤ St.card`!)
  have hOC_le1 : OddCyc.card ≤ 1 := by
    by_contra hgt
    obtain ⟨O₁, hO1, O₂, hO2, hO12⟩ := Finset.one_lt_card.mp (by omega : 1 < OddCyc.card)
    obtain ⟨h1W, h1odd, h1ge3, f₁, h1inj, h1O, h1arr⟩ := hOC O₁ hO1
    obtain ⟨h2W, h2odd, h2ge3, f₂, h2inj, h2O, h2arr⟩ := hOC O₂ hO2
    have h5_1 := (oddCyc_selected_card hs Z.hsF hDne (hdg.2.2.2.2.2 Z.s Z.hsF)
      (h1W.trans hWJ) h1odd h1ge3 h1inj h1O h1arr).2 (fun _ h => Finset.notMem_empty _ h)
    have h5_2 := (oddCyc_selected_card hs Z.hsF hDne (hdg.2.2.2.2.2 Z.s Z.hsF)
      (h2W.trans hWJ) h2odd h2ge3 h2inj h2O h2arr).2 (fun _ h => Finset.notMem_empty _ h)
    have hdisj_St : Disjoint (St.filter (fun e => e.2.1 ∈ O₁ ∧ e.2.2 ∈ O₁))
        (St.filter (fun e => e.2.1 ∈ O₂ ∧ e.2.2 ∈ O₂)) := by
      rw [Finset.disjoint_left]; intro e he1 he2
      exact Finset.disjoint_left.mp (hOCdisj O₁ hO1 O₂ hO2 hO12)
        (Finset.mem_filter.mp he1).2.1 (Finset.mem_filter.mp he2).2.1
    have hcard_u := Finset.card_le_card (Finset.union_subset
      (Finset.filter_subset (fun e => e.2.1 ∈ O₁ ∧ e.2.2 ∈ O₁) St)
      (Finset.filter_subset (fun e => e.2.1 ∈ O₂ ∧ e.2.2 ∈ O₂) St))
    rw [Finset.card_union_of_disjoint hdisj_St] at hcard_u
    have h5_1' : 5 ≤ (St.filter (fun e => e.2.1 ∈ O₁ ∧ e.2.2 ∈ O₁)).card := h5_1
    have h5_2' : 5 ≤ (St.filter (fun e => e.2.1 ∈ O₂ ∧ e.2.2 ∈ O₂)).card := h5_2
    omega
  have hbarL := involution_matching_barrier L DJ DJ (Finset.Subset.refl _) mateL hinvL hDfixL (fun x hne => hH_to_L _ _ (hadjL x hne))
  let ExpOutL := Finset.univ.filter (fun x : J => x ∉ DJ ∧ mateL x = x)
  have hExpOut_le : ExpOutL.card ≤ OddStarts.card + OddCyc.card := by
    let E1 := ExpOutL.filter (fun x : J => ∃ a ∈ OddStarts, x.1 = a)
    let E2 := ExpOutL.filter (fun x : J => ∃ O ∈ OddCyc, x.1 = pick0 O)
    have hcov : ExpOutL ⊆ E1 ∪ E2 := fun x hx => by
      obtain ⟨_, hxND, hfx⟩ := Finset.mem_filter.mp hx
      rcases (hfixL x hxND).mp hfx with ⟨a, ha, heq⟩ | ⟨O, hO, heq⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, a, ha, by simpa using heq⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, O, hO, heq⟩)
    have hE1 : E1.card ≤ OddStarts.card := Finset.card_le_card_of_injOn Subtype.val
      (fun x hx => by obtain ⟨_, a, ha, rfl⟩ := Finset.mem_filter.mp hx; exact ha) (fun _ _ _ _ h => Subtype.ext h)
    have hE2 : E2.card ≤ OddCyc.card := Finset.card_le_card_of_injOn
      (fun x => if h : ∃ O ∈ OddCyc, x.1 = pick0 O then Classical.choose h else ∅)
      (fun x hx => by have h := (Finset.mem_filter.mp hx).2; simp only [dif_pos h]; exact (Classical.choose_spec h).1)
      (fun x₁ h1 x₂ h2 heq => by
        have he1 := (Finset.mem_filter.mp h1).2; have he2 := (Finset.mem_filter.mp h2).2
        simp only [dif_pos he1, dif_pos he2] at heq
        exact Subtype.ext ((Classical.choose_spec he1).2.trans ((congrArg pick0 heq).trans (Classical.choose_spec he2).2.symm)))
    exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hE1 hE2))
  have hbarL1 : oddComponentsCount Grem + (DJ.filter (fun x : J => x ∉ DJ ∧ mateL x = x)).card ≤
      ExpOutL.card + (DJ.card - DJ.card) := hbarL.1
  have hOdd1 : OddStarts.card = 1 := by omega
  have hOC1 : OddCyc.card = 1 := by omega
  have hExpOut2 : ExpOutL.card = 2 := by omega
  have hOddComps2 : oddComponentsCount Grem = 2 := by omega
  have htightL : oddComponentsCount Grem = ExpOutL.card + (DJ.card - DJ.card) := by omega
  obtain ⟨_, _, hExpL_prop, _⟩ := hbarL.2 htightL
  obtain ⟨P_s, hPs_eq⟩ := Finset.card_eq_one.mp hOdd1
  obtain ⟨O, hO_eq⟩ := Finset.card_eq_one.mp hOC1
  have hPs_mem : P_s ∈ OddStarts := hPs_eq ▸ Finset.mem_singleton_self P_s
  have hPs_S : P_s ∈ Starts := (Finset.mem_filter.mp hPs_mem).1
  have hPs_W : P_s ∈ W := (Finset.mem_filter.mp hPs_S).1
  have hPs_st : ∀ x, ¬ shiftArrow K {q} J Z.F Z.s x P_s := (Finset.mem_filter.mp hPs_S).2
  have hPs_J : P_s ∈ J := hWJ hPs_W
  have hPs_ND : (⟨P_s, hPs_J⟩ : J) ∉ DJ := fun h => (activeSet_mem_iff.mp hPs_W).2 (Finset.mem_filter.mp h).2
  have hO_A : O ∈ OddCyc := hO_eq ▸ Finset.mem_singleton_self O
  obtain ⟨hOW, hOodd, hOge3, fO, hfOinj, hfOO, hfOarr⟩ := hOC O hO_A
  set vO := pick0 O
  have hvO_O : vO ∈ O := hpick0 O (Finset.card_pos.mp (by omega))
  have hvO_W : vO ∈ W := hOW hvO_O; have hvO_J : vO ∈ J := hWJ hvO_W
  have hvO_ND : (⟨vO, hvO_J⟩ : J) ∉ DJ := fun h => (activeSet_mem_iff.mp hvO_W).2 (Finset.mem_filter.mp h).2
  let U_Pcyc := Grem.connectedComponentMk ⟨⟨vO, hvO_J⟩, hvO_ND⟩
  let U_P := Grem.connectedComponentMk ⟨⟨P_s, hPs_J⟩, hPs_ND⟩
  have hvO_Exp : (⟨vO, hvO_J⟩ : J) ∈ ExpOutL :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvO_ND, (hfixL _ hvO_ND).mpr (Or.inr ⟨O, hO_A, rfl⟩)⟩
  have hPs_Exp : (⟨P_s, hPs_J⟩ : J) ∈ ExpOutL :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPs_ND, (hfixL _ hPs_ND).mpr (Or.inl ⟨P_s, hPs_mem, rfl⟩)⟩
  have hPs_ne_vO : (⟨P_s, hPs_J⟩ : J) ≠ ⟨vO, hvO_J⟩ := by
    intro heq
    have heq' : P_s = vO := congrArg Subtype.val heq
    have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
      (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
      (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (himg.symm ▸ hvO_O)
    have hpr := hfOarr (finPred r); rw [finSucc_finPred_eq hOge3 r, hr, ← heq'] at hpr
    exact hPs_st _ hpr
  have hUP_ne_UO : U_Pcyc ≠ U_P := fun hcc =>
    hPs_ne_vO (((hExpL_prop ⟨vO, hvO_J⟩ hvO_Exp hvO_ND).2 ⟨⟨P_s, hPs_J⟩, hPs_ND⟩ hcc.symm).1
      ((hfixL _ hPs_ND).mpr (Or.inl ⟨P_s, hPs_mem, rfl⟩)))
  have hUO_odd : Odd U_Pcyc.supp.ncard := (hExpL_prop ⟨vO, hvO_J⟩ hvO_Exp hvO_ND).1
  have hUP_odd : Odd U_P.supp.ncard := (hExpL_prop ⟨P_s, hPs_J⟩ hPs_Exp hPs_ND).1
  have hOddComps_only : ∀ c : Grem.ConnectedComponent, Odd c.supp.ncard → c = U_Pcyc ∨ c = U_P := by
    letI := ccFintype Grem
    let OddC := Finset.univ.filter (fun c : Grem.ConnectedComponent => Odd c.supp.ncard)
    have hOddC_card : OddC.card = 2 := by
      have : oddComponentsCount Grem = OddC.card := by
        unfold oddComponentsCount; rw [← Set.ncard_coe_finset]; congr 1; ext c; simp [OddC]
      omega
    have hsub : ({U_Pcyc, U_P} : Finset _) ⊆ OddC :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUO_odd⟩,
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUP_odd⟩)⟩
    have heq : OddC = {U_Pcyc, U_P} := (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hUP_ne_UO, hOddC_card])).symm
    intro c hc
    have hmem : c ∈ ({U_Pcyc, U_P} : Finset _) := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  -- Right-exposing matching `mateR` to get `P_e` outside `U_Pcyc`
  set P_e := fdPathEnd hfd P_s
  have hPe_W : P_e ∈ W := fdWalk_mem hfd hPs_W _ _ (fdPathAt_spec hfd hPs_W hPs_st (by have := fdPathLen_pos hfd hPs_W hPs_st; omega))
  have hPe_J : P_e ∈ J := hWJ hPe_W
  have hPe_ND : (⟨P_e, hPe_J⟩ : J) ∉ DJ := fun h => (activeSet_mem_iff.mp hPe_W).2 (Finset.mem_filter.mp h).2
  obtain ⟨OddCycR, mateR, hOCR, _, hOCallR, hinvR, hDfixR, hadjR, _, _, hfixR⟩ :=
    hmatch_for (fun _ => true)
  have hOCR_eq : OddCycR = {O} := by
    have hO_in_R : O ∈ OddCycR := by
      obtain ⟨O', hO'R, hO'mem⟩ := hOCallR O.card fO hOodd hOge3 hfOinj hfOarr
      obtain ⟨_, h'odd, h'ge3, f', hf'inj, hf'O, hf'arr⟩ := hOCR O' hO'R
      obtain ⟨O'', hO''L, hO''mem⟩ := hOCall O'.card f' h'odd h'ge3 hf'inj hf'arr
      have hO''eq : O'' = O := Finset.mem_singleton.mp (hO_eq ▸ hO''L)
      have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
        (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
        (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
      have himg' : Finset.univ.image f' = O' := Finset.eq_of_subset_of_card_le
        (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hf'O r)
        (by rw [Finset.card_image_of_injective _ hf'inj, Finset.card_univ, Fintype.card_fin])
      have hsub1 : O ⊆ O' := fun x hx => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hx); exact hO'mem r
      have hsub2 : O' ⊆ O := fun x hx => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (himg'.symm ▸ hx); exact hO''eq ▸ hO''mem r
      exact (Finset.Subset.antisymm hsub2 hsub1) ▸ hO'R
    refine Finset.Subset.antisymm (fun O' hO'R => ?_) (Finset.singleton_subset_iff.mpr hO_in_R)
    obtain ⟨_, h'odd, h'ge3, f', hf'inj, hf'O, hf'arr⟩ := hOCR O' hO'R
    obtain ⟨O'', hO''L, hO''mem⟩ := hOCall O'.card f' h'odd h'ge3 hf'inj hf'arr
    have hO''eq : O'' = O := Finset.mem_singleton.mp (hO_eq ▸ hO''L)
    have himg' : Finset.univ.image f' = O' := Finset.eq_of_subset_of_card_le
      (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hf'O r)
      (by rw [Finset.card_image_of_injective _ hf'inj, Finset.card_univ, Fintype.card_fin])
    have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
      (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
      (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
    have hsub1 : O' ⊆ O := fun x hx => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (himg'.symm ▸ hx); exact hO''eq ▸ hO''mem r
    obtain ⟨r0, _, hr0⟩ := Finset.mem_image.mp (himg.symm ▸ hsub1 (hf'O ⟨0, by omega⟩))
    have hstep : ∀ x ∈ O', ∀ y, shiftArrow K {q} J Z.F Z.s x y → y ∈ O' := fun x hx y hxy => by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (himg'.symm ▸ hx)
      rw [hdg.2.2.2.2.1 Z.s Z.hsF (f' r) y _ hxy (hf'arr r)]; exact hf'O _
    have hall : ∀ n : ℕ, fO ⟨(r0.1 + n) % O.card, Nat.mod_lt _ (by omega)⟩ ∈ O' := by
      intro n; induction n with
      | zero => simpa [Nat.mod_eq_of_lt r0.2, hr0] using hf'O ⟨0, by omega⟩
      | succ n ih =>
        have hs_eq : finSucc (⟨(r0.1 + n) % O.card, Nat.mod_lt _ (by omega)⟩ : Fin O.card) =
            ⟨(r0.1 + (n + 1)) % O.card, Nat.mod_lt _ (by omega)⟩ := by ext; simp [finSucc, Nat.add_assoc]
        exact hstep _ ih _ (hs_eq ▸ hfOarr _)
    have hsub2 : O ⊆ O' := fun x hx => by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hx)
      have hmod : (r0.1 + (r.1 + O.card - r0.1)) % O.card = r.1 := by
        have : r0.1 + (r.1 + O.card - r0.1) = O.card + r.1 := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt r.2]
      convert hall (r.1 + O.card - r0.1) using 2; ext; exact hmod.symm
    exact Finset.mem_singleton.mpr (Finset.Subset.antisymm hsub1 hsub2)
  have hbarR := involution_matching_barrier L DJ DJ (Finset.Subset.refl _) mateR hinvR hDfixR (fun x hne => hH_to_L _ _ (hadjR x hne))
  let ExpOutR := Finset.univ.filter (fun x : J => x ∉ DJ ∧ mateR x = x)
  have hExpOutR_le : ExpOutR.card ≤ 2 := by
    have hsub : ExpOutR ⊆ {⟨P_e, hPe_J⟩, ⟨vO, hvO_J⟩} := fun x hx => by
      obtain ⟨_, hxND, hfx⟩ := Finset.mem_filter.mp hx
      rcases (hfixR x hxND).mp hfx with ⟨a, ha, heq⟩ | ⟨O', hO', heq⟩
      · have ha_eq : a = P_s := Finset.mem_singleton.mp (hPs_eq ▸ ha); rw [ha_eq] at heq
        exact Finset.mem_insert.mpr (Or.inl (Subtype.ext (by simpa [P_e] using heq)))
      · have hO'_eq : O' = O := Finset.mem_singleton.mp (hOCR_eq ▸ hO'); rw [hO'_eq] at heq
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Subtype.ext heq)))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have htightR : oddComponentsCount Grem = ExpOutR.card + (DJ.card - DJ.card) := by
    have h1 : oddComponentsCount Grem + (DJ.filter (fun x : J => x ∉ DJ ∧ mateR x = x)).card ≤
        ExpOutR.card + (DJ.card - DJ.card) := hbarR.1
    omega
  obtain ⟨_, _, hExpR_prop, _⟩ := hbarR.2 htightR
  have hPe_fixR : mateR ⟨P_e, hPe_J⟩ = ⟨P_e, hPe_J⟩ := (hfixR _ hPe_ND).mpr (Or.inl ⟨P_s, hPs_mem, by simp [P_e]⟩)
  have hvO_ExpR : (⟨vO, hvO_J⟩ : J) ∈ ExpOutR :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvO_ND, (hfixR _ hvO_ND).mpr (Or.inr ⟨O, hOCR_eq ▸ Finset.mem_singleton_self O, rfl⟩)⟩
  have hPe_ne_vO : (⟨P_e, hPe_J⟩ : J) ≠ ⟨vO, hvO_J⟩ := by
    intro heq
    have heq' : P_e = vO := congrArg Subtype.val heq
    have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
      (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
      (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (himg.symm ▸ hvO_O)
    exact fdPathAt_end hfd hPs_W hPs_st _ (heq'.symm ▸ hr ▸ hfOarr r)
  have hPe_ne_UO : Grem.connectedComponentMk ⟨⟨P_e, hPe_J⟩, hPe_ND⟩ ≠ U_Pcyc := fun hcc =>
    hPe_ne_vO (((hExpR_prop ⟨vO, hvO_J⟩ hvO_ExpR hvO_ND).2 ⟨⟨P_e, hPe_J⟩, hPe_ND⟩ hcc).1 hPe_fixR)
  -- `O` lies entirely in `U_Pcyc`, and `St.card = 5`, `O.card = 5`!
  have hO_cc_UO : ∀ x ∈ O, ∀ (hxJ : x ∈ J) (hxN : (⟨x, hxJ⟩ : J) ∉ DJ),
      Grem.connectedComponentMk ⟨⟨x, hxJ⟩, hxN⟩ = U_Pcyc := by
    have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
      (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
      (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
    have hO_ND : ∀ x ∈ O, ∀ hx : x ∈ J, (⟨x, hx⟩ : J) ∉ DJ := fun x hx hxJ h =>
      (activeSet_mem_iff.mp (hOW hx)).2 (Finset.mem_filter.mp h).2
    have hstep : ∀ r : Fin O.card,
        Grem.connectedComponentMk ⟨⟨fO r, hWJ (hOW (hfOO r))⟩, hO_ND _ (hfOO r) _⟩ =
        Grem.connectedComponentMk ⟨⟨fO (finSucc r), hWJ (hOW (hfOO (finSucc r)))⟩, hO_ND _ (hfOO _) _⟩ :=
      fun r => cc_adj (hH_to_L _ _ (hdg.2.2.2.2.2 Z.s Z.hsF _ _ (hfOarr r)))
    have h0 : ∀ n : ℕ, (hn : n < O.card) →
        Grem.connectedComponentMk ⟨⟨fO ⟨0, by omega⟩, hWJ (hOW (hfOO _))⟩, hO_ND _ (hfOO _) _⟩ =
        Grem.connectedComponentMk ⟨⟨fO ⟨n, hn⟩, hWJ (hOW (hfOO _))⟩, hO_ND _ (hfOO _) _⟩ := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        have hs_eq : finSucc (⟨n, by omega⟩ : Fin O.card) = ⟨n + 1, hn⟩ := by
          ext; simp [finSucc, Nat.mod_eq_of_lt hn]
        exact (ih (by omega)).trans (hs_eq ▸ hstep ⟨n, by omega⟩)
    obtain ⟨rv, _, hrv⟩ := Finset.mem_image.mp (himg.symm ▸ hvO_O)
    intro x hxO hxJ hxN
    obtain ⟨rx, _, hrx⟩ := Finset.mem_image.mp (himg.symm ▸ hxO)
    have h1 := (h0 rx.1 rx.2).symm.trans (h0 rv.1 rv.2)
    have he1 : (⟨⟨fO rx, hWJ (hOW (hfOO rx))⟩, hO_ND _ (hfOO rx) _⟩ : {w : J // w ∉ DJ}) = ⟨⟨x, hxJ⟩, hxN⟩ :=
      Subtype.ext (Subtype.ext hrx)
    have he2 : (⟨⟨fO rv, hWJ (hOW (hfOO rv))⟩, hO_ND _ (hfOO rv) _⟩ : {w : J // w ∉ DJ}) = ⟨⟨vO, hvO_J⟩, hvO_ND⟩ :=
      Subtype.ext (Subtype.ext hrv)
    show Grem.connectedComponentMk ⟨⟨x, hxJ⟩, hxN⟩ = Grem.connectedComponentMk ⟨⟨vO, hvO_J⟩, hvO_ND⟩
    rw [← he1, ← he2]; exact h1
  let GoodVerts : Finset (Fin d → ℝ) := J.filter (fun x =>
    ∃ (hx : x ∈ J) (hxN : (⟨x, hx⟩ : J) ∉ DJ), Grem.connectedComponentMk ⟨⟨x, hx⟩, hxN⟩ ≠ U_Pcyc)
  let GoodRoles := ((J ×ˢ ({false, true} : Finset Bool)).filter (fun r => hasRole K {q} J Z.F Z.s r)).filter
    (fun r => r.1 ∈ GoodVerts)
  let UnchGood : Finset (Role d) := {(P_s, true), (P_e, false)}
  have hUnch_card : UnchGood.card = 2 := Finset.card_pair (by simp)
  have hGood_disj_ext : ∀ e ∈ selectedArrows K q J Z.F ∅ ∅, e.1 = Z.s →
      ¬ isTwoVertexPath K {q} J Z.F (Z.ρ.termS e) e.2.2 e.2.1 → Z.ρ.extRole e ∉ GoodRoles := by
    intro e heS het henc hrG
    obtain ⟨_, _, _, k, f, r₀, hfcyc, hfarr, he1, he2, _⟩ := Finset.mem_filter.mp heS
    obtain ⟨O', hO'L, hO'mem⟩ := hOCall k (fun r => (f r).1) hfcyc.1 hfcyc.2.1
      (fun r₁ r₂ h => hfcyc.2.2.1 (Subtype.ext h)) (fun r => het ▸ hfarr r)
    have hO'eq : O' = O := Finset.mem_singleton.mp (hO_eq ▸ hO'L)
    have he1O : e.2.1 ∈ O := hO'eq ▸ (he1 ▸ hO'mem r₀)
    have he2O : e.2.2 ∈ O := hO'eq ▸ (he2 ▸ hO'mem (finSucc r₀))
    have hO_ND : ∀ x ∈ O, ∀ hx : x ∈ J, (⟨x, hx⟩ : J) ∉ DJ := fun x hx hxJ h =>
      (activeSet_mem_iff.mp (hOW hx)).2 (Finset.mem_filter.mp h).2
    obtain ⟨_, hrJ, hrN, hrU⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hrG).2
    have hex := Z.ρ.ext_spec e heS henc
    cases hrb : (Z.ρ.extRole e).2
    · simp only [hrb, ↓reduceIte] at hex
      have hH : H.Adj ⟨(Z.ρ.extRole e).1, hrJ⟩ ⟨e.2.2, hWJ (hOW he2O)⟩ := ⟨hex.2.2.2.2.2.1, hex.2.2.2.2.2.2.1⟩
      have hadjG : Grem.Adj ⟨⟨(Z.ρ.extRole e).1, hrJ⟩, hrN⟩ ⟨⟨e.2.2, hWJ (hOW he2O)⟩, hO_ND _ he2O _⟩ := hH_to_L _ _ hH
      exact hrU ((cc_adj hadjG).trans (hO_cc_UO e.2.2 he2O _ _))
    · simp only [hrb, Bool.true_eq_false, ↓reduceIte] at hex
      have hH : H.Adj ⟨e.2.1, hWJ (hOW he1O)⟩ ⟨(Z.ρ.extRole e).1, hrJ⟩ := ⟨hex.2.2.2.2.2.1, hex.2.2.2.2.2.2.1⟩
      have hadjG : Grem.Adj ⟨⟨e.2.1, hWJ (hOW he1O)⟩, hO_ND _ he1O _⟩ ⟨⟨(Z.ρ.extRole e).1, hrJ⟩, hrN⟩ := hH_to_L _ _ hH
      exact hrU ((cc_adj hadjG).symm.trans (hO_cc_UO e.2.1 he1O _ _))
  have hnet_base := pivotal_good_net_bound (useLJ := true) hd hK hJ hq hqJ hTF Z.hF (Finset.disjoint_empty_left _) Z.ρ Z.hsF DJ
    (fun x hx => Or.inr (Or.inl (Finset.mem_filter.mp hx).2))
    (Finset.empty_subset _)
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    U_Pcyc
    (fun e heC het h1 _ ⟨h1D, _⟩ => (activeSet_mem_iff.mp (het ▸ (Finset.mem_filter.mp heC).2).1.2.1).2 (Finset.mem_filter.mp h1D).2)
    (fun e heC het h1 _ h1D _ _ => False.elim ((activeSet_mem_iff.mp (het ▸ (Finset.mem_filter.mp heC).2).1.2.1).2 (Finset.mem_filter.mp h1D).2))
    (fun e heC het _ h2 h2D _ _ => False.elim ((activeSet_mem_iff.mp (het ▸ (Finset.mem_filter.mp heC).2).1.1).2 (Finset.mem_filter.mp h2D).2))
    UnchGood
    (fun r hr => by
      rcases Finset.mem_insert.mp hr with rfl | h2
      · refine ⟨⟨hPs_J, Or.inr ⟨hPs_W, hPs_st⟩⟩, ⟨hPs_J, hPs_ND, hUP_ne_UO.symm⟩, ?_⟩
        rintro ⟨e, heC, het, ⟨_, hEq⟩ | ⟨hF', _⟩⟩
        · exact Finset.disjoint_left.mp hOdd_disj_Chg hPs_mem (Finset.mem_filter.mpr ⟨hPs_S, e, heC, het, hEq.symm⟩)
        · exact Bool.noConfusion hF'
      · rw [Finset.mem_singleton.mp h2]
        refine ⟨⟨hPe_J, Or.inr ⟨hPe_W, fdPathAt_end hfd hPs_W hPs_st⟩⟩, ⟨hPe_J, hPe_ND, hPe_ne_UO⟩, ?_⟩
        rintro ⟨e, heC, het, ⟨hT', _⟩ | ⟨_, hEq⟩⟩
        · exact Bool.noConfusion hT'
        · have h2vt : isTwoVertexPath K {q} J Z.F Z.s e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
          have he22S : e.2.2 ∈ Starts := Finset.mem_filter.mpr ⟨h2vt.1.2.1, h2vt.2.1⟩
          have he22C : e.2.2 ∈ ChgStarts := Finset.mem_filter.mpr ⟨he22S, e, heC, het, rfl⟩
          have hlen2 := hChg_len2 e.2.2 he22C
          have hend2 : fdPathEnd hfd e.2.2 = e.2.1 := by
            have hspec := fdPathAt_spec hfd h2vt.1.2.1 h2vt.2.1 (k := 1) (by omega)
            have h1w : fdWalk (shiftArrow K {q} J Z.F Z.s) e.2.2 1 = some e.2.1 := by
              simp [fdWalk, (fdNext_eq_some hfd).mpr h2vt.1]
            simpa [fdPathEnd, hlen2] using Option.some.inj (hspec.symm.trans h1w)
          have hEqS := (fdPathAt_disjoint hfd hPs_W hPs_st h2vt.1.2.1 h2vt.2.1
            (by have := fdPathLen_pos hfd hPs_W hPs_st; omega) (by omega) (hEq.trans hend2.symm)).1
          exact Finset.disjoint_left.mp hOdd_disj_Chg (hEqS ▸ hPs_mem) he22C)
  have hbud0 := sparse_role_budget hd hK hJ hq hqJ hTF Z.hF
    (fun e he => selected_selectable e he) Z.ρ Z.hsF GoodRoles ∅
    (Finset.filter_subset _ _) (Finset.empty_subset _)
    hGood_disj_ext (fun _ _ _ _ => Finset.notMem_empty _)
    (Finset.disjoint_empty_left _)
    (fun _ _ _ => ⟨fun _ _ _ => Finset.notMem_empty _, fun _ _ _ => Finset.notMem_empty _⟩)
    2 (hUnch_card ▸ hnet_base)
  change St.card + 0 + 2 ≤ sent Z.ρ Z.s + 2 * (D.card + uncharged Z.ρ Z.s) at hbud0
  have hSt5 : St.card = 5 := by omega
  have hStExt4 : StExt.card = 4 := by
    have hsp := Finset.card_filter_add_card_filter_not (s := St)
      (p := fun e => isTwoVertexPath K {q} J Z.F (Z.ρ.termS e) e.2.2 e.2.1)
    have hChg1 : StChg.card = 1 := by
      have : StChg.card = sent Z.ρ Z.s := by unfold sent chargingArrows; congr 1; ext e; simp [StChg, St]; tauto
      omega
    change StChg.card + StExt.card = St.card at hsp; omega
  -- Every arrow on `O` is in `St` (`O.card ≤ St.card = 5`), AND `5 ≤ O.card` (triangle-free odd cycle!), so `O.card = 5`!
  have hO5 : O.card = 5 := by
    have hge5 : 5 ≤ O.card := odd_cycle_length_five hTF (show IsOddCycleMap H O.card (fun r => ⟨fO r, hWJ (hOW (hfOO r))⟩) from
      ⟨hOodd, hOge3, fun r₁ r₂ h => hfOinj (congrArg Subtype.val h), fun r => hdg.2.2.2.2.2 Z.s Z.hsF _ _ (hfOarr r)⟩)
    have hle5 : O.card ≤ St.card := by
      refine Finset.card_le_card_of_injOn (fun x => (Z.s, x, if h : ∃ r, fO r = x then fO (finSucc (Classical.choose h)) else 0)) ?_ ?_
      · intro x hxO
        have hxO' : x ∈ O := Finset.mem_coe.mp hxO
        have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
          (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
          (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
        have hex : ∃ r, fO r = x := by obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (himg.symm ▸ hxO'); exact ⟨r, hr⟩
        set r := Classical.choose hex
        have hr : fO r = x := Classical.choose_spec hex
        change (Z.s, x, if h : ∃ r, fO r = x then fO (finSucc (Classical.choose h)) else 0) ∈ St
        rw [dif_pos hex]
        have hpred_arr : shiftArrow K {q} J Z.F Z.s (fO (finPred r)) x := by
          have h := hfOarr (finPred r); rwa [finSucc_finPred_eq hOge3 r, hr] at h
        have hsel : isSelectableArrow K {q} J Z.F Z.s x (fO (finSucc r)) :=
          ⟨Z.hsF, hr ▸ hfOarr r, ⟨fO (finPred r), fun h => finPred_ne_finSucc_of_ge3 hOge3 r (hfOinj h), hpred_arr⟩,
           ⟨fO (finSucc (finSucc r)), fun h => finSucc_finSucc_ne_of_ge3 hOge3 r (hfOinj (h.trans hr.symm)), hfOarr (finSucc r)⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Z.hsF, Finset.mem_product.mpr ⟨hWJ (hOW hxO'), hWJ (hOW (hfOO (finSucc r)))⟩⟩,
          hsel, hDne, O.card, fun l => ⟨fO l, hWJ (hOW (hfOO l))⟩, r,
          ⟨hOodd, hOge3, fun r₁ r₂ h => hfOinj (congrArg Subtype.val h), fun l => hdg.2.2.2.2.2 Z.s Z.hsF _ _ (hfOarr l)⟩,
          hfOarr, hr.symm, rfl, ⟨Finset.notMem_empty _, Finset.notMem_empty _, fun h => Finset.notMem_empty _ h.1, fun h => Finset.notMem_empty _ h.1⟩⟩, rfl⟩
      · intro x₁ _ x₂ _ heq; exact congrArg (fun p => p.2.1) heq
    omega
  -- Cast `fO` to `f5 : Fin 5 → J` and `Pcyc : Finset J`
  let f5 : Fin 5 → J := fun r => ⟨fO (Fin.cast hO5.symm r), hWJ (hOW (hfOO _))⟩
  let Pcyc : Finset J := Finset.univ.image f5
  have hf5_inj : Function.Injective f5 := fun r₁ r₂ h => by
    have h1 := hfOinj (congrArg Subtype.val h)
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  have hf5_arr : ∀ r : Fin 5, shiftArrow K {q} J Z.F Z.s (f5 r).1 (f5 (finSucc r)).1 := fun r => by
    have h := hfOarr (Fin.cast hO5.symm r)
    convert h using 2; simp [f5, finSucc, hO5]
  have hPcyc_eq_O : Pcyc.image Subtype.val = O := by
    ext x; simp only [Pcyc, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨r, rfl⟩; exact hfOO _
    · intro hxO
      have himg : Finset.univ.image fO = O := Finset.eq_of_subset_of_card_le
        (fun y hy => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy; exact hfOO r)
        (by rw [Finset.card_image_of_injective _ hfOinj, Finset.card_univ, Fintype.card_fin])
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hxO)
      exact ⟨Fin.cast hO5 r, by simp [f5]⟩
  have hSt_on_f5 : ∀ e ∈ St, ∃ r : Fin 5, e.2.1 = (f5 r).1 ∧ e.2.2 = (f5 (finSucc r)).1 := by
    intro e he
    obtain ⟨heS, het⟩ := Finset.mem_filter.mp he
    obtain ⟨_, _, _, k, f', r₀, hf'cyc, hf'arr, he1, he2, _⟩ := Finset.mem_filter.mp heS
    obtain ⟨O', hO'L, hO'mem⟩ := hOCall k (fun r => (f' r).1) hf'cyc.1 hf'cyc.2.1
      (fun r₁ r₂ h => hf'cyc.2.2.1 (Subtype.ext h)) (fun r => het ▸ hf'arr r)
    have hO'eq : O' = O := Finset.mem_singleton.mp (hO_eq ▸ hO'L)
    have he1O : e.2.1 ∈ O := hO'eq ▸ (he1 ▸ hO'mem r₀)
    obtain ⟨x, hxPcyc, hx1⟩ := Finset.mem_image.mp (hPcyc_eq_O.symm ▸ he1O)
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxPcyc
    refine ⟨r, hx1.symm, ?_⟩
    have harr_e : shiftArrow K {q} J Z.F Z.s e.2.1 e.2.2 := het ▸ (selected_selectable e heS).2.1
    exact hdg.2.2.2.2.1 Z.s Z.hsF (f5 r).1 _ _ (hx1.symm ▸ harr_e) (hf5_arr r)
  have hPcyc_ND : ∀ x ∈ Pcyc, x ∉ DJ := fun x hx h =>
    (activeSet_mem_iff.mp (hOW (hPcyc_eq_O ▸ Finset.mem_image_of_mem _ hx))).2 (Finset.mem_filter.mp h).2
  have hPcyc_cc : ∀ x ∈ Pcyc, ∀ hxN : x ∉ DJ, Grem.connectedComponentMk ⟨x, hxN⟩ = U_Pcyc := fun x hx hxN =>
    hO_cc_UO x.1 (hPcyc_eq_O ▸ Finset.mem_image_of_mem _ hx) x.2 hxN
  -- `mateL` maps `Pcyc` into `Pcyc` (since every vertex on `f5` has unique out/in neighbors on `f5`)
  have hmate_Pcyc : ∀ x ∈ Pcyc, mateL x ∈ Pcyc := by
    intro x hx
    by_cases hfx : mateL x = x
    · rwa [hfx]
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      rcases harrL (f5 r) hfx with h1 | h2
      · have heq := hdg.2.2.2.2.1 Z.s Z.hsF (f5 r).1 _ _ h1 (hf5_arr r)
        have : mateL (f5 r) = f5 (finSucc r) := Subtype.ext heq
        rw [this]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · have hpr := hf5_arr (finPred r); rw [finSucc_finPred_eq (by decide) r] at hpr
        have heq := hdg.2.2.2.1 Z.s Z.hsF (f5 r).1 _ _ h2 hpr
        have : mateL (f5 r) = f5 (finPred r) := Subtype.ext heq
        rw [this]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  -- Now prove (a) boundary-cap inequality and (b) strict slack contradiction!
  let AllRoles := (J ×ˢ ({false, true} : Finset Bool)).filter (fun r => hasRole K {q} J Z.F Z.s r)
  let SuppRoles := (J ×ˢ ({false, true} : Finset Bool)).filter (fun r =>
    hasRole K {q} J Z.F Z.s r ∧
    ∃ e ∈ chargingArrows Z.ρ, Z.ρ.termS e = Z.s ∧
      ((r.2 = false ∧ r.1 ≠ e.2.2 ∧ shiftArrow K {q} J Z.F e.1 r.1 e.2.1) ∨
       (r.2 = true ∧ r.1 ≠ e.2.1 ∧ shiftArrow K {q} J Z.F e.1 e.2.2 r.1)))
  let Arr := (chargingArrows Z.ρ).filter (fun e => Z.ρ.termS e = Z.s)
  let ExtImg := StExt.image Z.ρ.extRole
  have hExt_inj : Set.InjOn Z.ρ.extRole (StExt : Set _) := fun e₁ h1 e₂ h2 heq => by
    obtain ⟨h1St, h1nc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
    obtain ⟨h2St, h2nc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
    obtain ⟨h1S, h1t⟩ := Finset.mem_filter.mp h1St; obtain ⟨h2S, h2t⟩ := Finset.mem_filter.mp h2St
    exact Z.ρ.ext_inj e₁ h1S e₂ h2S (h1t.trans h2t.symm) h1nc h2nc heq
  have hExt_card : ExtImg.card = 4 := by rw [Finset.card_image_of_injOn hExt_inj, hStExt4]
  have hExt_sub_All : ExtImg ⊆ AllRoles := fun r hr => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨heSt, henc⟩ := Finset.mem_filter.mp he
    obtain ⟨heS, het⟩ := Finset.mem_filter.mp heSt
    have hex := Z.ρ.ext_spec e heS henc
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hex.1, by cases (Z.ρ.extRole e).2 <;> simp⟩, het ▸ hex.2.2.2.1⟩
  have hDisj_Ext_Supp : Disjoint ExtImg SuppRoles := by
    rw [Finset.disjoint_left]; intro r hrE hrS
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hrE
    obtain ⟨he₁St, he₁nc⟩ := Finset.mem_filter.mp he₁; obtain ⟨he₁S, he₁t⟩ := Finset.mem_filter.mp he₁St
    obtain ⟨_, _, e₂, he₂C, he₂t, hfl⟩ := Finset.mem_filter.mp hrS
    obtain ⟨he₂S, he₂2v⟩ := Finset.mem_filter.mp he₂C
    have hd := (Z.ρ.supp_disj_ext Z.s Z.hsF).1 e₁ he₁S he₁t he₁nc e₂ he₂S he₂t (he₂t ▸ he₂2v)
    rcases hfl with ⟨hb, hne, harr⟩ | ⟨hb, hne, harr⟩
    · exact hd.1 _ hne harr (Prod.ext rfl hb)
    · exact hd.2 _ hne harr (Prod.ext rfl hb)
  -- Helper: `Starts \ ChgStarts = {P_s}` (since `uncharged = 1` and `P_s ∈ Starts \ ChgStarts`)
  have hUnchStarts_eq : Starts \ ChgStarts = {P_s} := by
    have hPs_NC : P_s ∉ ChgStarts := fun h => Finset.disjoint_left.mp hOdd_disj_Chg hPs_mem h
    refine (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hPs_S, hPs_NC⟩)) ?_).symm
    rw [Finset.card_singleton, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hStarts_card, hChg_card]
    unfold uncharged at hunch1; omega
  refine ⟨u, v, Pcyc, f5, U_Pcyc, U_P, mateL, huv, hDJ_eq, hsup, hunch1, hsent1, hSt5, hStExt4,
    hf5_inj, rfl, hf5_arr, hSt_on_f5, hPcyc_ND, hPcyc_cc, hUP_ne_UO, hUO_odd, hUP_odd, hOddComps_only,
    hinvL, hDfixL, hadjL, ?_, hmate_Pcyc, ?_, ?_⟩
  · intro x hxND hfx
    rcases (hfixL x hxND).mp hfx with ⟨a, ha, heq⟩ | ⟨O', hO', heq⟩
    · have ha_eq : a = P_s := Finset.mem_singleton.mp (hPs_eq ▸ ha); rw [ha_eq] at heq
      right; have : (⟨x, hxND⟩ : {w : J // w ∉ DJ}) = ⟨⟨P_s, hPs_J⟩, hPs_ND⟩ := Subtype.ext (Subtype.ext heq)
      rw [this]
    · have hO'_eq : O' = O := Finset.mem_singleton.mp (hO_eq ▸ hO'); rw [hO'_eq] at heq
      left
      obtain ⟨y, hyPcyc, hy⟩ := Finset.mem_image.mp (hPcyc_eq_O.symm ▸ (heq ▸ hvO_O : x.1 ∈ O))
      exact (Subtype.ext hy.symm : x = y) ▸ hyPcyc
  · -- (a) Boundary-cap inequality!
    intro D0 A hdisj_AD0 hA_bdry hDJ_disj hA_in_UPcyc hPcyc_sub
    let Aval := A.image Subtype.val
    let D0val := D0.image Subtype.val
    let InRoles := AllRoles.filter (fun r => r.1 ∈ Aval)
    let D0Roles := AllRoles.filter (fun r => r.1 ∈ D0val)
    let ExtOut := StExt.filter (fun e => (Z.ρ.extRole e).1 ∉ (A ∪ D0).image Subtype.val)
    have hdisj_ADval : Disjoint Aval D0val := by
      rw [Finset.disjoint_left]; intro x h1 h2
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp h2
      exact Finset.disjoint_left.mp hdisj_AD0 ha ((Subtype.ext hab : b = a) ▸ hb)
    -- (1) `4 ≤ ExtOut.card + (ExtImg ∩ InRoles).card + (ExtImg ∩ D0Roles).card`
    have h4_split : 4 ≤ ExtOut.card + (ExtImg ∩ InRoles).card + (ExtImg ∩ D0Roles).card := by
      have hsub : StExt ⊆ ExtOut ∪ StExt.filter (fun e => Z.ρ.extRole e ∈ InRoles) ∪
          StExt.filter (fun e => Z.ρ.extRole e ∈ D0Roles) := by
        intro e he
        by_cases hAD : (Z.ρ.extRole e).1 ∈ (A ∪ D0).image Subtype.val
        · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hAD
          have hrAll : Z.ρ.extRole e ∈ AllRoles := hExt_sub_All (Finset.mem_image_of_mem _ he)
          rcases Finset.mem_union.mp hx with hxA | hxD0
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨he, Finset.mem_filter.mpr ⟨hrAll, hxe ▸ Finset.mem_image_of_mem _ hxA⟩⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨he, Finset.mem_filter.mpr ⟨hrAll, hxe ▸ Finset.mem_image_of_mem _ hxD0⟩⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hAD⟩))
      have hle1 : (StExt.filter (fun e => Z.ρ.extRole e ∈ InRoles)).card ≤ (ExtImg ∩ InRoles).card :=
        Finset.card_le_card_of_injOn Z.ρ.extRole
          (fun e he => by
            have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
            exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ he'.1, he'.2⟩)
          (fun e₁ h1 e₂ h2 h => hExt_inj (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1
            (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1 h)
      have hle2 : (StExt.filter (fun e => Z.ρ.extRole e ∈ D0Roles)).card ≤ (ExtImg ∩ D0Roles).card :=
        Finset.card_le_card_of_injOn Z.ρ.extRole
          (fun e he => by
            have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
            exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ he'.1, he'.2⟩)
          (fun e₁ h1 e₂ h2 h => hExt_inj (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1
            (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1 h)
      have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      omega
    -- (2) Every `r ∈ InRoles` is a charged-pair role!
    let ChgIn := InRoles.filter (fun r =>
      ∃ e ∈ Arr, (r.2 = true ∧ r.1 = e.2.2) ∨ (r.2 = false ∧ r.1 = e.2.1))
    have hIn_eq_ChgIn : InRoles = ChgIn := by
      refine Finset.Subset.antisymm (fun r hr => Finset.mem_filter.mpr ⟨hr, ?_⟩) (Finset.filter_subset _ _)
      obtain ⟨hrAll, hrA⟩ := Finset.mem_filter.mp hr
      obtain ⟨a, haA, hra⟩ := Finset.mem_image.mp hrA
      have haND : a ∉ DJ := fun h => Finset.disjoint_left.mp hDJ_disj h haA
      have hrND : r.1 ∉ D := fun h => haND (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hra ▸ h⟩)
      have hrRole := (Finset.mem_filter.mp hrAll).2
      have haU : Grem.connectedComponentMk ⟨a, haND⟩ = U_Pcyc := hA_in_UPcyc a haA haND
      cases hrb : r.2
      · -- `r.2 = false`: `isPathEnd r.1`, so `r.1 = fdPathEnd s` for some `s ∈ Starts`, and `s ≠ P_s` (since `cc(P_e) ≠ U_Pcyc`), so `s ∈ ChgStarts`!
        rw [hasRole, hrb] at hrRole
        have hEnd : isPathEnd K {q} J Z.F Z.s r.1 := hrRole.2.resolve_left hrND
        have hrE : r.1 ∈ fdEnds W (shiftArrow K {q} J Z.F Z.s) := Finset.mem_filter.mpr ⟨hEnd.1, hEnd.2⟩
        obtain ⟨s0, hs0S, hs0E⟩ := (fdPathEnd_bij hfd).2 r.1 hrE
        have hs0C : s0 ∈ ChgStarts := by
          by_contra hs0NC
          have hs0P : s0 = P_s := Finset.mem_singleton.mp (hUnchStarts_eq ▸ Finset.mem_sdiff.mpr ⟨hs0S, hs0NC⟩)
          have hreq : r.1 = P_e := hs0E.symm.trans (by rw [hs0P])
          have haPe : (⟨a, haND⟩ : {w : J // w ∉ DJ}) = ⟨⟨P_e, hPe_J⟩, hPe_ND⟩ :=
            Subtype.ext (Subtype.ext (hra.trans hreq))
          exact hPe_ne_UO (haPe ▸ haU)
        obtain ⟨_, e, heC, het, rfl⟩ := Finset.mem_filter.mp hs0C
        have h2vt : isTwoVertexPath K {q} J Z.F Z.s e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
        have hlen2 := hChg_len2 e.2.2 hs0C
        have hend2 : fdPathEnd hfd e.2.2 = e.2.1 := by
          have hspec := fdPathAt_spec hfd h2vt.1.2.1 h2vt.2.1 (k := 1) (by omega)
          have h1w : fdWalk (shiftArrow K {q} J Z.F Z.s) e.2.2 1 = some e.2.1 := by
            simp [fdWalk, (fdNext_eq_some hfd).mpr h2vt.1]
          simpa [fdPathEnd, hlen2] using Option.some.inj (hspec.symm.trans h1w)
        exact ⟨e, Finset.mem_filter.mpr ⟨heC, het⟩, Or.inr ⟨rfl, hs0E.symm.trans hend2⟩⟩
      · -- `r.2 = true`: `isPathStart r.1`, and `r.1 ≠ P_s` (since `cc(P_s) ≠ U_Pcyc`), so `r.1 ∈ ChgStarts`!
        rw [hasRole, hrb] at hrRole
        have hSt' : isPathStart K {q} J Z.F Z.s r.1 := hrRole.2.resolve_left hrND
        have hrS : r.1 ∈ Starts := Finset.mem_filter.mpr ⟨hSt'.1, hSt'.2⟩
        have hrC : r.1 ∈ ChgStarts := by
          by_contra hrNC
          have hrP : r.1 = P_s := Finset.mem_singleton.mp (hUnchStarts_eq ▸ Finset.mem_sdiff.mpr ⟨hrS, hrNC⟩)
          have haPs : (⟨a, haND⟩ : {w : J // w ∉ DJ}) = ⟨⟨P_s, hPs_J⟩, hPs_ND⟩ :=
            Subtype.ext (Subtype.ext (hra.trans hrP))
          exact hUP_ne_UO (haU.symm.trans (by rw [haPs]))
        obtain ⟨_, e, heC, het, heq⟩ := Finset.mem_filter.mp hrC
        exact ⟨e, Finset.mem_filter.mpr ⟨heC, het⟩, Or.inl ⟨rfl, heq.symm⟩⟩
    -- (3) One-step bound: `(ExtImg ∩ InRoles).card ≤ (SuppFromA ∩ D0Roles).card`!
    let SuppFromA := SuppRoles.filter (fun r =>
      ∃ e ∈ Arr,
        (r.2 = false ∧ r.1 ≠ e.2.2 ∧ shiftArrow K {q} J Z.F e.1 r.1 e.2.1 ∧ e.2.1 ∈ Aval) ∨
        (r.2 = true ∧ r.1 ≠ e.2.1 ∧ shiftArrow K {q} J Z.F e.1 e.2.2 r.1 ∧ e.2.2 ∈ Aval))
    let chgInOf : ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) → Finset (Role d) := fun e =>
      ChgIn.filter (fun r => (r.2 = true ∧ r.1 = e.2.2) ∨ (r.2 = false ∧ r.1 = e.2.1))
    let suppInOf : ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) → Finset (Role d) := fun e =>
      (SuppRoles ∩ InRoles).filter (fun r =>
        (r.2 = false ∧ r.1 ≠ e.2.2 ∧ shiftArrow K {q} J Z.F e.1 r.1 e.2.1) ∨
        (r.2 = true ∧ r.1 ≠ e.2.1 ∧ shiftArrow K {q} J Z.F e.1 e.2.2 r.1))
    let suppD0Of : ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) → Finset (Role d) := fun e =>
      (SuppFromA ∩ D0Roles).filter (fun r =>
        (r.2 = false ∧ r.1 ≠ e.2.2 ∧ shiftArrow K {q} J Z.F e.1 r.1 e.2.1) ∨
        (r.2 = true ∧ r.1 ≠ e.2.1 ∧ shiftArrow K {q} J Z.F e.1 e.2.2 r.1))
    have hper_e_A : ∀ e ∈ Arr, (chgInOf e).card ≤ (suppInOf e).card + (suppD0Of e).card := by
      intro e heA
      obtain ⟨heC, het⟩ := Finset.mem_filter.mp heA
      obtain ⟨heS, h2v⟩ := Finset.mem_filter.mp heC
      have hsel := selected_selectable e heS
      have hsupp := Z.ρ.supp_spec e heS h2v
      obtain ⟨x_fl, hxne, hxarr⟩ := hsel.2.2.1
      obtain ⟨z_fl, hzne, hzarr⟩ := hsel.2.2.2
      have hx_role : hasRole K {q} J Z.F Z.s (x_fl, false) := het ▸ (hsupp.1 x_fl hxne hxarr).1
      have hz_role : hasRole K {q} J Z.F Z.s (z_fl, true) := het ▸ (hsupp.2 z_fl hzne hzarr).1
      have hx_Supp : (x_fl, false) ∈ SuppRoles := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx_role.1, by simp⟩, hx_role, e, heC, het, Or.inl ⟨rfl, hxne, hxarr⟩⟩
      have hz_Supp : (z_fl, true) ∈ SuppRoles := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hz_role.1, by simp⟩, hz_role, e, heC, het, Or.inr ⟨rfl, hzne, hzarr⟩⟩
      have hchg_sub : chgInOf e ⊆ {(e.2.2, true), (e.2.1, false)} := fun r hr => by
        rcases (Finset.mem_filter.mp hr).2 with ⟨hT, hb⟩ | ⟨hF', ha⟩
        · exact Finset.mem_insert.mpr (Or.inl (Prod.ext hb hT))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext ha hF')))
      have hmap : ∀ r ∈ chgInOf e, (if r.2 then (z_fl, true) else (x_fl, false)) ∈ suppInOf e ∪ suppD0Of e := by
        intro r hr
        have hrIn := (Finset.mem_filter.mp hr).1
        have hrAval : r.1 ∈ Aval := (Finset.mem_filter.mp (Finset.mem_filter.mp hrIn).1).2
        obtain ⟨aJ, haA, hra⟩ := Finset.mem_image.mp hrAval
        rcases (Finset.mem_filter.mp hr).2 with ⟨hT, hb⟩ | ⟨hF', ha⟩
        · rw [if_pos hT]
          have hbA : e.2.2 ∈ Aval := hb ▸ hrAval
          have hzH : H.Adj aJ ⟨z_fl, hz_role.1⟩ := by
            have h1 := hdg.2.2.2.2.2 e.1 hsel.1 e.2.2 z_fl hzarr
            have haeq : aJ.1 = e.2.2 := hra.trans hb
            exact ⟨haeq.symm ▸ h1.1, haeq.symm ▸ h1.2⟩
          rcases hA_bdry aJ haA ⟨z_fl, hz_role.1⟩ (hH_to_L _ _ hzH) with hzA | hzD0
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hz_Supp,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz_role.1, by simp⟩, hz_role⟩,
                Finset.mem_image_of_mem _ hzA⟩⟩, Or.inr ⟨rfl, hzne, hzarr⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨hz_Supp, e, heA, Or.inr ⟨rfl, hzne, hzarr, hbA⟩⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz_role.1, by simp⟩, hz_role⟩,
                Finset.mem_image_of_mem _ hzD0⟩⟩, Or.inr ⟨rfl, hzne, hzarr⟩⟩)
        · rw [if_neg (by simp [hF'])]
          have haAval : e.2.1 ∈ Aval := ha ▸ hrAval
          have hxH : H.Adj aJ ⟨x_fl, hx_role.1⟩ := by
            have h1 := hdg.2.2.2.2.2 e.1 hsel.1 x_fl e.2.1 hxarr
            have haeq : aJ.1 = e.2.1 := hra.trans ha
            exact SimpleGraph.Adj.symm (G := H) ⟨haeq.symm ▸ h1.1, haeq.symm ▸ h1.2⟩
          rcases hA_bdry aJ haA ⟨x_fl, hx_role.1⟩ (hH_to_L _ _ hxH) with hxA | hxD0
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hx_Supp,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx_role.1, by simp⟩, hx_role⟩,
                Finset.mem_image_of_mem _ hxA⟩⟩, Or.inl ⟨rfl, hxne, hxarr⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨hx_Supp, e, heA, Or.inl ⟨rfl, hxne, hxarr, haAval⟩⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx_role.1, by simp⟩, hx_role⟩,
                Finset.mem_image_of_mem _ hxD0⟩⟩, Or.inl ⟨rfl, hxne, hxarr⟩⟩)
      have hinj : Set.InjOn (fun r : Role d => if r.2 then (z_fl, true) else (x_fl, false)) (chgInOf e : Set _) := by
        intro r₁ h1 r₂ h2 heq
        have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
        have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
        rcases h1' with ⟨hT1, hb1⟩ | ⟨hF1, ha1⟩ <;> rcases h2' with ⟨hT2, hb2⟩ | ⟨hF2, ha2⟩
        · exact Prod.ext (hb1.trans hb2.symm) (hT1.trans hT2.symm)
        · simp [hT1, hF2] at heq
        · simp [hF1, hT2] at heq
        · exact Prod.ext (ha1.trans ha2.symm) (hF1.trans hF2.symm)
      exact (Finset.card_le_card_of_injOn _ (fun r hr => hmap r (Finset.mem_coe.mp hr)) hinj).trans (Finset.card_union_le _ _)
    have hChg_cov : ChgIn ⊆ Arr.biUnion chgInOf := fun r hr => by
      obtain ⟨_, e, heA, hmatch⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_biUnion.mpr ⟨e, heA, Finset.mem_filter.mpr ⟨hr, hmatch⟩⟩
    have hsupp_disj : ∀ (S0 : Finset (Role d)), S0 ⊆ SuppRoles →
        ∀ e₁ ∈ Arr, ∀ e₂ ∈ Arr, e₁ ≠ e₂ →
        Disjoint (S0.filter (fun r => (r.2 = false ∧ r.1 ≠ e₁.2.2 ∧ shiftArrow K {q} J Z.F e₁.1 r.1 e₁.2.1) ∨
            (r.2 = true ∧ r.1 ≠ e₁.2.1 ∧ shiftArrow K {q} J Z.F e₁.1 e₁.2.2 r.1)))
          (S0.filter (fun r => (r.2 = false ∧ r.1 ≠ e₂.2.2 ∧ shiftArrow K {q} J Z.F e₂.1 r.1 e₂.2.1) ∨
            (r.2 = true ∧ r.1 ≠ e₂.2.1 ∧ shiftArrow K {q} J Z.F e₂.1 e₂.2.2 r.1))) := by
      intro S0 _ e₁ h1 e₂ h2 hne
      obtain ⟨h1C, h1t⟩ := Finset.mem_filter.mp h1; obtain ⟨h2C, h2t⟩ := Finset.mem_filter.mp h2
      obtain ⟨h1S, h12v⟩ := Finset.mem_filter.mp h1C; obtain ⟨h2S, h22v⟩ := Finset.mem_filter.mp h2C
      rw [Finset.disjoint_left]; intro r hr1 hr2
      rcases (Finset.mem_filter.mp hr1).2 with ⟨hF1, hne1, ha1⟩ | ⟨hT1, hne1, ha1⟩ <;>
        rcases (Finset.mem_filter.mp hr2).2 with ⟨hF2, hne2, ha2⟩ | ⟨hT2, hne2, ha2⟩
      · exact hne ((Z.ρ.supp_disj_ext Z.s Z.hsF).2 e₁ h1S e₂ h2S h1t h2t (h1t ▸ h12v) (h2t ▸ h22v)
          (Or.inl ⟨r.1, hne1, hne2, ha1, ha2⟩))
      · exact absurd (hF1.symm.trans hT2) (by decide)
      · exact absurd (hT1.symm.trans hF2) (by decide)
      · exact hne ((Z.ρ.supp_disj_ext Z.s Z.hsF).2 e₁ h1S e₂ h2S h1t h2t (h1t ▸ h12v) (h2t ▸ h22v)
          (Or.inr ⟨r.1, hne1, hne2, ha1, ha2⟩))
    have hChg_le : ChgIn.card ≤ (SuppRoles ∩ InRoles).card + (SuppFromA ∩ D0Roles).card := by
      have h1 : ChgIn.card ≤ ∑ e ∈ Arr, (chgInOf e).card := (Finset.card_le_card hChg_cov).trans Finset.card_biUnion_le
      have h2 : ∑ e ∈ Arr, (chgInOf e).card ≤ ∑ e ∈ Arr, (suppInOf e).card + ∑ e ∈ Arr, (suppD0Of e).card := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hper_e_A
      have h3 : ∑ e ∈ Arr, (suppInOf e).card ≤ (SuppRoles ∩ InRoles).card := by
        rw [← Finset.card_biUnion (hsupp_disj (SuppRoles ∩ InRoles) Finset.inter_subset_left)]
        exact Finset.card_le_card (fun r hr => by obtain ⟨e, _, hr'⟩ := Finset.mem_biUnion.mp hr; exact (Finset.mem_filter.mp hr').1)
      have h4 : ∑ e ∈ Arr, (suppD0Of e).card ≤ (SuppFromA ∩ D0Roles).card := by
        rw [← Finset.card_biUnion (hsupp_disj (SuppFromA ∩ D0Roles) ((Finset.inter_subset_left).trans (Finset.filter_subset _ _)))]
        exact Finset.card_le_card (fun r hr => by obtain ⟨e, _, hr'⟩ := Finset.mem_biUnion.mp hr; exact (Finset.mem_filter.mp hr').1)
      omega
    have hExtIn_le : (ExtImg ∩ InRoles).card ≤ (SuppFromA ∩ D0Roles).card := by
      have hdisj : Disjoint (ExtImg ∩ InRoles) (SuppRoles ∩ InRoles) :=
        Finset.disjoint_left.mpr fun r h1 h2 =>
          Finset.disjoint_left.mp hDisj_Ext_Supp (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
      have hsub : (ExtImg ∩ InRoles) ∪ (SuppRoles ∩ InRoles) ⊆ InRoles :=
        Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      have hle' : (ExtImg ∩ InRoles).card + (SuppRoles ∩ InRoles).card ≤ ChgIn.card := by
        rw [← hIn_eq_ChgIn, ← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hsub
      omega
    -- (4) Bound `(ExtImg ∩ D0Roles).card + (SuppFromA ∩ D0Roles).card` by `∑ w ∈ D0, cap w`!
    let GoodD0 := (ExtImg ∩ D0Roles) ∪ (SuppFromA ∩ D0Roles)
    have hdisj_ED : Disjoint (ExtImg ∩ D0Roles) (SuppFromA ∩ D0Roles) :=
      Finset.disjoint_left.mpr fun r h1 h2 =>
        Finset.disjoint_left.mp hDisj_Ext_Supp (Finset.mem_inter.mp h1).1
          (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).1
    have hGoodD0_card : GoodD0.card = (ExtImg ∩ D0Roles).card + (SuppFromA ∩ D0Roles).card :=
      Finset.card_union_of_disjoint hdisj_ED
    have hGoodD0_le : GoodD0.card ≤ ∑ w ∈ D0,
        (if w ∈ DJ then (if (∀ a ∈ A, ¬ H.Adj w a) ∧ Pcyc ⊆ A then 0 else 2) else if w ∈ Pcyc then 0 else 1) := by
      have hfib : GoodD0.card = ∑ w ∈ D0, (GoodD0.filter (fun r => r.1 = w.1)).card := by
        have hpart : GoodD0 = D0.biUnion (fun w => GoodD0.filter (fun r => r.1 = w.1)) := by
          ext r; simp only [Finset.mem_biUnion, Finset.mem_filter]
          constructor
          · intro hr
            have hrD0 : r ∈ D0Roles := by
              rcases Finset.mem_union.mp hr with h1 | h2
              · exact (Finset.mem_inter.mp h1).2
              · exact (Finset.mem_inter.mp h2).2
            obtain ⟨w, hwD0, hwr⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hrD0).2
            exact ⟨w, hwD0, hr, hwr.symm⟩
          · rintro ⟨_, _, hr, _⟩; exact hr
        conv_lhs => rw [hpart]
        refine Finset.card_biUnion fun w₁ _ w₂ _ hne => ?_
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro r h1 h2
        exact hne (Subtype.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      rw [hfib]
      refine Finset.sum_le_sum fun w hwD0 => ?_
      let Fw := GoodD0.filter (fun r => r.1 = w.1)
      by_cases hwDJ : w ∈ DJ
      · rw [if_pos hwDJ]
        by_cases hnoA : (∀ a ∈ A, ¬ H.Adj w a) ∧ Pcyc ⊆ A
        · rw [if_pos hnoA]
          have hEmp : Fw = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr; intro r hr
            obtain ⟨hrG, hrw⟩ := Finset.mem_filter.mp hr
            rcases Finset.mem_union.mp hrG with hE | hS
            · obtain ⟨e, he, hre⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hE).1
              obtain ⟨heSt, henc⟩ := Finset.mem_filter.mp he; obtain ⟨heS, het⟩ := Finset.mem_filter.mp heSt
              obtain ⟨r₀, he1, he2⟩ := hSt_on_f5 e heSt
              have hex := Z.ρ.ext_spec e heS henc
              cases hrb : (Z.ρ.extRole e).2
              · simp only [hrb, ↓reduceIte] at hex
                have hH : H.Adj w (f5 (finSucc r₀)) := by
                  have h1 : (Z.ρ.extRole e).1 = w.1 := by rw [hre, hrw]
                  exact ⟨by rw [← h1, ← he2]; exact hex.2.2.2.2.2.1, by rw [← h1, ← he2]; exact hex.2.2.2.2.2.2.1⟩
                exact hnoA.1 _ (hnoA.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))) hH
              · simp only [hrb, Bool.true_eq_false, ↓reduceIte] at hex
                have hH : H.Adj w (f5 r₀) := by
                  have h1 : (Z.ρ.extRole e).1 = w.1 := by rw [hre, hrw]
                  exact SimpleGraph.Adj.symm (G := H)
                    ⟨by rw [← h1, ← he1]; exact hex.2.2.2.2.2.1, by rw [← h1, ← he1]; exact hex.2.2.2.2.2.2.1⟩
                exact hnoA.1 _ (hnoA.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))) hH
            · obtain ⟨_, e, heA, hfl⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hS).1
              have he1F := (selected_selectable e (Finset.mem_filter.mp (Finset.mem_filter.mp heA).1).1).1
              rcases hfl with ⟨_, _, harr, haA⟩ | ⟨_, _, harr, hbA⟩
              · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp haA
                have hH : H.Adj w a := by
                  have := hdg.2.2.2.2.2 e.1 he1F r.1 e.2.1 harr
                  rw [hrw, ← hae] at this; exact this
                exact hnoA.1 a ha hH
              · obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp hbA
                have hH : H.Adj w b := by
                  have h1 := hdg.2.2.2.2.2 e.1 he1F e.2.2 r.1 harr
                  rw [← hbe, hrw] at h1
                  exact SimpleGraph.Adj.symm (G := H) h1
                exact hnoA.1 b hb hH
          change Fw.card ≤ 0; rw [hEmp, Finset.card_empty]
        · rw [if_neg hnoA]
          have hsub : Fw ⊆ {(w.1, false), (w.1, true)} := fun r hr => by
            have hrw := (Finset.mem_filter.mp hr).2
            cases hrb : r.2
            · exact Finset.mem_insert.mpr (Or.inl (Prod.ext hrw hrb))
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext hrw hrb)))
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
      · rw [if_neg hwDJ]
        by_cases hwPcyc : w ∈ Pcyc
        · rw [if_pos hwPcyc]
          have hEmp : Fw = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr; intro r hr
            obtain ⟨hrG, hrw⟩ := Finset.mem_filter.mp hr
            have hrAll : r ∈ AllRoles := by
              rcases Finset.mem_union.mp hrG with h1 | h2
              · exact (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).1
              · exact (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).1
            have hrRole := (Finset.mem_filter.mp hrAll).2
            obtain ⟨k0, _, hk0⟩ := Finset.mem_image.mp hwPcyc
            have hwND : w.1 ∉ D := fun h => hwDJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hpred := hf5_arr (finPred k0); rw [finSucc_finPred_eq (by decide) k0, hk0] at hpred
            have hsucc := hf5_arr k0; rw [hk0] at hsucc
            cases hrb : r.2
            · rw [hasRole, hrb, hrw] at hrRole
              exact (hrRole.2.resolve_left hwND).2 _ hsucc
            · rw [hasRole, hrb, hrw] at hrRole
              exact (hrRole.2.resolve_left hwND).2 _ hpred
          change Fw.card ≤ 0; rw [hEmp, Finset.card_empty]
        · rw [if_neg hwPcyc]
          -- `w ∉ DJ` and `w ∉ Pcyc`: if `Fw.Nonempty`, then `w` is `H`-adjacent to `A ∪ Pcyc ⊆ U_Pcyc`,
          -- so `cc(w) = U_Pcyc ≠ cc(P_s)`, hence `w` cannot have BOTH `(w.1, true)` and `(w.1, false)` in `AllRoles`!
          by_contra hgt; push_neg at hgt
          have hgt' : 2 ≤ Fw.card := hgt
          have hsub : Fw ⊆ {(w.1, false), (w.1, true)} := fun r hr => by
            have hrw := (Finset.mem_filter.mp hr).2
            cases hrb : r.2
            · exact Finset.mem_insert.mpr (Or.inl (Prod.ext hrw hrb))
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext hrw hrb)))
          have heq2 : Fw = {(w.1, false), (w.1, true)} := Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_pair (by simp)]; omega)
          have hFmem : (w.1, false) ∈ Fw := heq2 ▸ Finset.mem_insert_self _ _
          have hTmem : (w.1, true) ∈ Fw := heq2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hgetAll : ∀ r ∈ Fw, hasRole K {q} J Z.F Z.s r := fun r hr => by
            rcases Finset.mem_union.mp (Finset.mem_filter.mp hr).1 with h1 | h2
            · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).1).2
            · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).1).2
          have hwND : w.1 ∉ D := fun h => hwDJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hEnd : isPathEnd K {q} J Z.F Z.s w.1 := (hgetAll _ hFmem).2.resolve_left hwND
          have hSt' : isPathStart K {q} J Z.F Z.s w.1 := (hgetAll _ hTmem).2.resolve_left hwND
          -- Length of path starting at `w.1` is 1 (ODD!), so `w.1 = P_s`!
          have hlen1 : fdPathLen hfd w.1 = 1 := by
            have h1w : fdWalk (shiftArrow K {q} J Z.F Z.s) w.1 1 = none := by
              simp only [fdWalk, Option.bind_some]; unfold fdNext; rw [dif_neg (by push_neg; exact hEnd.2)]
            unfold fdPathLen; rw [dif_pos ⟨hSt'.1, hSt'.2⟩]
            apply le_antisymm (Nat.find_min' (fdWalk_terminates hfd hSt'.1 hSt'.2) h1w)
            by_contra hlt'; have h0 := Nat.find_spec (fdWalk_terminates hfd hSt'.1 hSt'.2)
            rw [show Nat.find (fdWalk_terminates hfd hSt'.1 hSt'.2) = 0 by omega] at h0; simp [fdWalk] at h0
          have hwPs : w.1 = P_s := Finset.mem_singleton.mp (hPs_eq ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hSt'.1, hSt'.2⟩, by rw [hlen1]; exact ⟨0, rfl⟩⟩)
          -- Yet `hFmem ∈ GoodD0` implies `w` is `H`-adjacent to `A ∪ Pcyc ⊆ U_Pcyc`, giving `cc(w) = U_Pcyc`, contradicting `cc(P_s) ≠ U_Pcyc`!
          have hwU : Grem.connectedComponentMk ⟨w, hwDJ⟩ = U_Pcyc := by
            rcases Finset.mem_union.mp (Finset.mem_filter.mp hFmem).1 with hE | hS
            · obtain ⟨e, he, hre⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hE).1
              obtain ⟨heSt, henc⟩ := Finset.mem_filter.mp he; obtain ⟨heS, _⟩ := Finset.mem_filter.mp heSt
              obtain ⟨r₀, _, he2⟩ := hSt_on_f5 e heSt
              have hex := Z.ρ.ext_spec e heS henc
              have hrb : (Z.ρ.extRole e).2 = false := congrArg Prod.snd hre
              have hfst : (Z.ρ.extRole e).1 = w.1 := congrArg Prod.fst hre
              simp only [hrb, ↓reduceIte] at hex
              have hH : H.Adj w (f5 (finSucc r₀)) :=
                ⟨by rw [← hfst, ← he2]; exact hex.2.2.2.2.2.1,
                 by rw [← hfst, ← he2]; exact hex.2.2.2.2.2.2.1⟩
              have hN2 := hPcyc_ND (f5 (finSucc r₀)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
              have hadjG : Grem.Adj ⟨w, hwDJ⟩ ⟨f5 (finSucc r₀), hN2⟩ := hH_to_L _ _ hH
              exact (cc_adj hadjG).trans (hPcyc_cc _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hN2)
            · obtain ⟨_, e, heA, hfl⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hS).1
              have he1F := (selected_selectable e (Finset.mem_filter.mp (Finset.mem_filter.mp heA).1).1).1
              rcases hfl with ⟨_, _, harr, haA⟩ | ⟨hT', _⟩
              · obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp haA
                have haND : a ∉ DJ := fun h => Finset.disjoint_left.mp hDJ_disj h ha
                have hH : H.Adj w a := by
                  have := hdg.2.2.2.2.2 e.1 he1F w.1 e.2.1 harr
                  rw [← hae] at this; exact this
                have hadjG : Grem.Adj ⟨w, hwDJ⟩ ⟨a, haND⟩ := hH_to_L _ _ hH
                exact (cc_adj hadjG).trans (hA_in_UPcyc a ha haND)
              · exact Bool.noConfusion hT'
          have hweq : (⟨w, hwDJ⟩ : {x : J // x ∉ DJ}) = ⟨⟨P_s, hPs_J⟩, hPs_ND⟩ := Subtype.ext (Subtype.ext hwPs)
          exact hUP_ne_UO (hwU.symm.trans (by rw [hweq]))
    change ExtOut.card + ∑ w ∈ D0,
        (if w ∈ DJ then (if (∀ a ∈ A, ¬ H.Adj w a) ∧ Pcyc ⊆ A then 0 else 2) else if w ∈ Pcyc then 0 else 1) ≥ 4
    omega
  · -- (b) Strict slack contradiction for `y ∈ DJ`!
    intro y hyDJ hyNotExt hySuppGood
    -- Subcase 1: `(y.1, false) ∉ SuppRoles` → `ExtraBlocked = {(y.1, false)}` gives `5 + 1 + 2 = 8 ≤ 7`!
    by_cases hySupp : (y.1, false) ∈ SuppRoles
    · -- Subcase 2: `(y.1, false) ∈ SuppRoles`, so `∃ e0 ∈ Arr` with `shiftArrow e0.1 y.1 e0.2.1` and `y.1 ≠ e0.2.2`!
      obtain ⟨_, _, e0, he0C, he0t, hfl⟩ := Finset.mem_filter.mp hySupp
      rcases hfl with ⟨_, hyne, harr0⟩ | ⟨hT, _⟩
      · obtain ⟨haJ, haN, haUO⟩ := hySuppGood e0 he0C he0t hyne harr0
        -- Prove `3 + (SuppRoles ∩ GoodRoles).card ≤ GoodRoles.card` by repeating `pivotal_good_net_bound`'s
        -- sum over `Arr` with `+1` strict drop at `e0` (where `(y.1, false) ∉ GoodRoles`!)!
        let ChgGood := GoodRoles.filter (fun r =>
          ∃ e ∈ Arr, (r.2 = true ∧ r.1 = e.2.2) ∨ (r.2 = false ∧ r.1 = e.2.1))
        let suppOf : ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) → Finset (Role d) := fun e =>
          (SuppRoles ∩ GoodRoles).filter (fun r =>
            (r.2 = false ∧ r.1 ≠ e.2.2 ∧ shiftArrow K {q} J Z.F e.1 r.1 e.2.1) ∨
            (r.2 = true ∧ r.1 ≠ e.2.1 ∧ shiftArrow K {q} J Z.F e.1 e.2.2 r.1))
        let chgOf : ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) → Finset (Role d) := fun e =>
          ChgGood.filter (fun r => (r.2 = true ∧ r.1 = e.2.2) ∨ (r.2 = false ∧ r.1 = e.2.1))
        have hper_e : ∀ e ∈ Arr, (suppOf e).card ≤ (chgOf e).card := by
          intro e heA
          obtain ⟨heC, het⟩ := Finset.mem_filter.mp heA
          obtain ⟨heS, h2v⟩ := Finset.mem_filter.mp heC
          have h2vt : isTwoVertexPath K {q} J Z.F Z.s e.2.2 e.2.1 := het ▸ h2v
          have hbW := h2vt.1.2.1; have haW := h2vt.1.1
          have hbJ := hWJ hbW; have haJ' := hWJ haW
          have hbND : (⟨e.2.2, hbJ⟩ : J) ∉ DJ := fun h => (activeSet_mem_iff.mp hbW).2 (Finset.mem_filter.mp h).2
          have haND : (⟨e.2.1, haJ'⟩ : J) ∉ DJ := fun h => (activeSet_mem_iff.mp haW).2 (Finset.mem_filter.mp h).2
          obtain ⟨_, hsel, _, k, f, r₀, hfcyc, hfarr, he1, he2, _⟩ := Finset.mem_filter.mp heS
          have he1F := hsel.1
          have hx_arr : shiftArrow K {q} J Z.F e.1 (f (finPred r₀)).1 e.2.1 := by
            have h := hfarr (finPred r₀); rw [finSucc_finPred_eq hfcyc.2.1 r₀, ← he1] at h; exact h
          have hz_arr : shiftArrow K {q} J Z.F e.1 e.2.2 (f (finSucc (finSucc r₀))).1 := by
            have h := hfarr (finSucc r₀); rw [← he2] at h; exact h
          have hsupp_sub : suppOf e ⊆ {((f (finPred r₀)).1, false), ((f (finSucc (finSucc r₀))).1, true)} := by
            intro r hr; obtain ⟨_, hfl'⟩ := Finset.mem_filter.mp hr
            rcases hfl' with ⟨hb, _, harr⟩ | ⟨hb, _, harr⟩
            · exact Finset.mem_insert.mpr (Or.inl (Prod.ext (hdg.2.2.2.1 e.1 he1F e.2.1 r.1 _ harr hx_arr) hb))
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext (hdg.2.2.2.2.1 e.1 he1F e.2.2 r.1 _ harr hz_arr) hb)))
          have hadj_ab : Grem.Adj ⟨⟨e.2.1, haJ'⟩, haND⟩ ⟨⟨e.2.2, hbJ⟩, hbND⟩ :=
            (hH_to_L _ _ (hdg.2.2.2.2.2 Z.s Z.hsF _ _ h2vt.1)).symm
          have hcc_ab : Grem.connectedComponentMk ⟨⟨e.2.1, haJ'⟩, haND⟩ = Grem.connectedComponentMk ⟨⟨e.2.2, hbJ⟩, hbND⟩ := cc_adj hadj_ab
          by_cases hUO : Grem.connectedComponentMk ⟨⟨e.2.1, haJ'⟩, haND⟩ = U_Pcyc
          · have hsupp0 : suppOf e = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr; intro r hr
              obtain ⟨_, hrJ, hrN, hrU⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_filter.mp hr).1).2).2
              rcases Finset.mem_insert.mp (hsupp_sub hr) with h1 | h2
              · have hfeq : (⟨r.1, hrJ⟩ : J) = f (finPred r₀) := Subtype.ext (congrArg Prod.fst h1)
                have hadj' : Grem.Adj ⟨⟨r.1, hrJ⟩, hrN⟩ ⟨⟨e.2.1, haJ'⟩, haND⟩ :=
                  hH_to_L _ _ (by show H.Adj ⟨r.1, hrJ⟩ ⟨e.2.1, haJ'⟩; rw [hfeq]; exact hdg.2.2.2.2.2 e.1 he1F _ _ hx_arr)
                exact hrU ((cc_adj hadj').trans hUO)
              · have hfeq : (⟨r.1, hrJ⟩ : J) = f (finSucc (finSucc r₀)) := Subtype.ext (congrArg Prod.fst (Finset.mem_singleton.mp h2))
                have hadj' : Grem.Adj ⟨⟨e.2.2, hbJ⟩, hbND⟩ ⟨⟨r.1, hrJ⟩, hrN⟩ :=
                  hH_to_L _ _ (by show H.Adj ⟨e.2.2, hbJ⟩ ⟨r.1, hrJ⟩; rw [hfeq]; exact hdg.2.2.2.2.2 e.1 he1F _ _ hz_arr)
                exact hrU ((cc_adj hadj').symm.trans (hcc_ab.symm.trans hUO))
            rw [hsupp0, Finset.card_empty]; exact Nat.zero_le _
          · have haGood : e.2.1 ∈ GoodVerts := Finset.mem_filter.mpr ⟨haJ', haJ', haND, hUO⟩
            have hbGood : e.2.2 ∈ GoodVerts := Finset.mem_filter.mpr ⟨hbJ, hbJ, hbND, hcc_ab.symm ▸ hUO⟩
            have hsub2 : ({(e.2.2, true), (e.2.1, false)} : Finset (Role d)) ⊆ chgOf e :=
              Finset.insert_subset_iff.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨hbJ, by simp⟩, hbJ, Or.inr ⟨hbW, h2vt.2.1⟩⟩, hbGood⟩,
                    e, heA, Or.inl ⟨rfl, rfl⟩⟩, Or.inl ⟨rfl, rfl⟩⟩,
                 Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨haJ', by simp⟩, haJ', Or.inr ⟨haW, h2vt.2.2⟩⟩, haGood⟩,
                    e, heA, Or.inr ⟨rfl, rfl⟩⟩, Or.inr ⟨rfl, rfl⟩⟩)⟩
            have h2le : 2 ≤ (chgOf e).card := by
              rw [← Finset.card_pair (show ((e.2.2, true) : Role d) ≠ (e.2.1, false) by simp)]
              exact Finset.card_le_card hsub2
            exact (Finset.card_le_card hsupp_sub).trans (Finset.card_le_two.trans h2le)
        -- Strict drop at `e0`: `(suppOf e0).card + 1 ≤ (chgOf e0).card`!
        have he0A : e0 ∈ Arr := Finset.mem_filter.mpr ⟨he0C, he0t⟩
        have hstrict_e0 : (suppOf e0).card + 1 ≤ (chgOf e0).card := by
          obtain ⟨he0S, h2v0⟩ := Finset.mem_filter.mp he0C
          have h2vt : isTwoVertexPath K {q} J Z.F Z.s e0.2.2 e0.2.1 := he0t ▸ h2v0
          have hbW := h2vt.1.2.1; have haW := h2vt.1.1; have hbJ := hWJ hbW
          have hbND : (⟨e0.2.2, hbJ⟩ : J) ∉ DJ := fun h => (activeSet_mem_iff.mp hbW).2 (Finset.mem_filter.mp h).2
          have hadj_ab : Grem.Adj ⟨⟨e0.2.1, haJ⟩, haN⟩ ⟨⟨e0.2.2, hbJ⟩, hbND⟩ :=
            (hH_to_L _ _ (hdg.2.2.2.2.2 Z.s Z.hsF _ _ h2vt.1)).symm
          have hcc_ab : Grem.connectedComponentMk ⟨⟨e0.2.1, haJ⟩, haN⟩ = Grem.connectedComponentMk ⟨⟨e0.2.2, hbJ⟩, hbND⟩ := cc_adj hadj_ab
          have haGood : e0.2.1 ∈ GoodVerts := Finset.mem_filter.mpr ⟨haJ, haJ, haN, haUO⟩
          have hbGood : e0.2.2 ∈ GoodVerts := Finset.mem_filter.mpr ⟨hbJ, hbJ, hbND, hcc_ab.symm ▸ haUO⟩
          have h2le : 2 ≤ (chgOf e0).card := by
            rw [← Finset.card_pair (show ((e0.2.2, true) : Role d) ≠ (e0.2.1, false) by simp)]
            exact Finset.card_le_card (Finset.insert_subset_iff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨hbJ, by simp⟩, hbJ, Or.inr ⟨hbW, h2vt.2.1⟩⟩, hbGood⟩,
                  e0, he0A, Or.inl ⟨rfl, rfl⟩⟩, Or.inl ⟨rfl, rfl⟩⟩,
               Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨haJ, by simp⟩, haJ, Or.inr ⟨haW, h2vt.2.2⟩⟩, haGood⟩,
                  e0, he0A, Or.inr ⟨rfl, rfl⟩⟩, Or.inr ⟨rfl, rfl⟩⟩)⟩)
          obtain ⟨_, hsel, _, k, f, r₀, hfcyc, hfarr, he1, he2, _⟩ := Finset.mem_filter.mp he0S
          have he1F := hsel.1
          have hz_arr : shiftArrow K {q} J Z.F e0.1 e0.2.2 (f (finSucc (finSucc r₀))).1 := by
            have h := hfarr (finSucc r₀); rw [← he2] at h; exact h
          have hsupp1 : suppOf e0 ⊆ {((f (finSucc (finSucc r₀))).1, true)} := by
            intro r hr; obtain ⟨hrIG, hfl'⟩ := Finset.mem_filter.mp hr
            rcases hfl' with ⟨hb, _, harr⟩ | ⟨hb, _, harr⟩
            · exfalso
              have hry : r.1 = y.1 := hdg.2.2.2.1 e0.1 he1F e0.2.1 r.1 y.1 harr harr0
              obtain ⟨_, hrJ, hrN, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hrIG).2).2
              exact hrN (by convert hyDJ using 1; exact Subtype.ext hry)
            · exact Finset.mem_singleton.mpr (Prod.ext (hdg.2.2.2.2.1 e0.1 he1F e0.2.2 r.1 _ harr hz_arr) hb)
          have hle1 : (suppOf e0).card ≤ 1 := (Finset.card_le_card hsupp1).trans (by simp)
          omega
        -- Sum over `Arr`!
        have hSupp_cov : SuppRoles ∩ GoodRoles ⊆ Arr.biUnion suppOf := fun r hr => by
          obtain ⟨_, _, e, heC, het, hfl'⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hr).1
          exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heC, het⟩, Finset.mem_filter.mpr ⟨hr, hfl'⟩⟩
        have hChg_disj : ∀ e₁ ∈ Arr, ∀ e₂ ∈ Arr, e₁ ≠ e₂ → Disjoint (chgOf e₁) (chgOf e₂) := by
          intro e₁ h1 e₂ h2 hne
          obtain ⟨h1C, h1t⟩ := Finset.mem_filter.mp h1; obtain ⟨h2C, h2t⟩ := Finset.mem_filter.mp h2
          obtain ⟨h1S, h12v⟩ := Finset.mem_filter.mp h1C; obtain ⟨h2S, h22v⟩ := Finset.mem_filter.mp h2C
          rw [Finset.disjoint_left]; intro r hr1 hr2
          rcases (Finset.mem_filter.mp hr1).2 with ⟨hT, hb1⟩ | ⟨hF', ha1⟩ <;>
            rcases (Finset.mem_filter.mp hr2).2 with ⟨hT2, hb2⟩ | ⟨hF2, ha2⟩
          · have hbeq := hb1.symm.trans hb2
            have haeq := hdg.2.2.2.2.1 Z.s Z.hsF e₁.2.2 _ _ (h1t ▸ h12v).1 (hbeq ▸ (h2t ▸ h22v).1)
            exact hne (Z.ρ.charge_inj e₁ h1S e₂ h2S h12v h22v (h1t.trans h2t.symm) hbeq haeq)
          · exact absurd (hT.symm.trans hF2) (by decide)
          · exact absurd (hF'.symm.trans hT2) (by decide)
          · have haeq := ha1.symm.trans ha2
            have hbeq := hdg.2.2.2.1 Z.s Z.hsF e₁.2.1 _ _ (h1t ▸ h12v).1 (haeq ▸ (h2t ▸ h22v).1)
            exact hne (Z.ρ.charge_inj e₁ h1S e₂ h2S h12v h22v (h1t.trans h2t.symm) hbeq haeq)
        have hsum_drop : (∑ e ∈ Arr, (suppOf e).card) + 1 ≤ ∑ e ∈ Arr, (chgOf e).card := by
          have h1 := Finset.add_sum_erase Arr (fun e => (suppOf e).card) he0A
          have h2 := Finset.add_sum_erase Arr (fun e => (chgOf e).card) he0A
          have hrest := Finset.sum_le_sum fun e (he : e ∈ Arr.erase e0) => hper_e e (Finset.mem_erase.mp he).2
          omega
        have hSupp_lt : (SuppRoles ∩ GoodRoles).card + 1 ≤ ChgGood.card := by
          have h1 : (SuppRoles ∩ GoodRoles).card ≤ ∑ e ∈ Arr, (suppOf e).card :=
            (Finset.card_le_card hSupp_cov).trans Finset.card_biUnion_le
          have h2 : ∑ e ∈ Arr, (chgOf e).card ≤ ChgGood.card := by
            rw [← Finset.card_biUnion hChg_disj]
            exact Finset.card_le_card fun r hr => by obtain ⟨e, _, hr'⟩ := Finset.mem_biUnion.mp hr; exact (Finset.mem_filter.mp hr').1
          omega
        have hUnch_sub : UnchGood ⊆ GoodRoles \ ChgGood := by
          intro r hr; rcases Finset.mem_insert.mp hr with rfl | h2
          · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hPs_J, by simp⟩, hPs_J, Or.inr ⟨hPs_W, hPs_st⟩⟩,
                Finset.mem_filter.mpr ⟨hPs_J, hPs_J, hPs_ND, hUP_ne_UO.symm⟩⟩, fun hC => ?_⟩
            obtain ⟨_, e, heA, ⟨_, hEq⟩ | ⟨hF', _⟩⟩ := Finset.mem_filter.mp hC
            · obtain ⟨heC, het⟩ := Finset.mem_filter.mp heA
              exact Finset.disjoint_left.mp hOdd_disj_Chg hPs_mem (Finset.mem_filter.mpr ⟨hPs_S, e, heC, het, hEq.symm⟩)
            · exact Bool.noConfusion hF'
          · rw [Finset.mem_singleton.mp h2]
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hPe_J, by simp⟩, hPe_J, Or.inr ⟨hPe_W, fdPathAt_end hfd hPs_W hPs_st⟩⟩,
                Finset.mem_filter.mpr ⟨hPe_J, hPe_J, hPe_ND, hPe_ne_UO⟩⟩, fun hC => ?_⟩
            obtain ⟨_, e, heA, ⟨hT', _⟩ | ⟨_, hEq⟩⟩ := Finset.mem_filter.mp hC
            · exact Bool.noConfusion hT'
            · obtain ⟨heC, het⟩ := Finset.mem_filter.mp heA
              have h2vt : isTwoVertexPath K {q} J Z.F Z.s e.2.2 e.2.1 := het ▸ (Finset.mem_filter.mp heC).2
              have he22S : e.2.2 ∈ Starts := Finset.mem_filter.mpr ⟨h2vt.1.2.1, h2vt.2.1⟩
              have he22C : e.2.2 ∈ ChgStarts := Finset.mem_filter.mpr ⟨he22S, e, heC, het, rfl⟩
              have hlen2 := hChg_len2 e.2.2 he22C
              have hend2 : fdPathEnd hfd e.2.2 = e.2.1 := by
                have hspec := fdPathAt_spec hfd h2vt.1.2.1 h2vt.2.1 (k := 1) (by omega)
                have h1w : fdWalk (shiftArrow K {q} J Z.F Z.s) e.2.2 1 = some e.2.1 := by
                  simp [fdWalk, (fdNext_eq_some hfd).mpr h2vt.1]
                simpa [fdPathEnd, hlen2] using Option.some.inj (hspec.symm.trans h1w)
              have hEqS := (fdPathAt_disjoint hfd hPs_W hPs_st h2vt.1.2.1 h2vt.2.1
                (by have := fdPathLen_pos hfd hPs_W hPs_st; omega) (by omega) (hEq.trans hend2.symm)).1
              exact Finset.disjoint_left.mp hOdd_disj_Chg (hEqS ▸ hPs_mem) he22C
        have hUnch_le : 2 ≤ (GoodRoles \ ChgGood).card := hUnch_card ▸ Finset.card_le_card hUnch_sub
        have hsp : (GoodRoles \ ChgGood).card + ChgGood.card = GoodRoles.card :=
          Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ GoodRoles : ChgGood ⊆ GoodRoles)
        have h3_net : 3 + (SuppRoles ∩ GoodRoles).card ≤ GoodRoles.card := by omega
        have hbud3 := sparse_role_budget hd hK hJ hq hqJ hTF Z.hF
          (fun e he => selected_selectable e he) Z.ρ Z.hsF GoodRoles ∅
          (Finset.filter_subset _ _) (Finset.empty_subset _)
          hGood_disj_ext (fun _ _ _ _ => Finset.notMem_empty _)
          (Finset.disjoint_empty_left _)
          (fun _ _ _ => ⟨fun _ _ _ => Finset.notMem_empty _, fun _ _ _ => Finset.notMem_empty _⟩)
          3 h3_net
        change St.card + 0 + 3 ≤ sent Z.ρ Z.s + 2 * (D.card + uncharged Z.ρ Z.s) at hbud3
        omega
      · exact Bool.noConfusion hT
    · -- Subcase 1: `(y.1, false) ∉ SuppRoles` → `ExtraBlocked = {(y.1, false)}` gives `5 + 1 + 2 = 8 ≤ 7`!
      have hyD : y.1 ∈ D := (Finset.mem_filter.mp hyDJ).2
      have hbud1 := sparse_role_budget hd hK hJ hq hqJ hTF Z.hF
        (fun e he => selected_selectable e he) Z.ρ Z.hsF GoodRoles {(y.1, false)}
        (Finset.filter_subset _ _)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨y.2, by simp⟩, y.2, Or.inl hyD⟩))
        hGood_disj_ext
        (fun e heS het henc hr => hyNotExt e (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨heS, het⟩, henc⟩)
          (Finset.mem_singleton.mp hr))
        (Finset.disjoint_singleton_left.mpr fun hG => by
          obtain ⟨_, hrJ, hrN, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hG).2
          exact hrN (by convert hyDJ))
        (fun e heC het => ⟨fun x hne harr h => by
          have hxy : x = y.1 := congrArg Prod.fst (Finset.mem_singleton.mp h)
          exact hySupp (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨y.2, by simp⟩,
            ⟨y.2, Or.inl hyD⟩, e, heC, het, Or.inl ⟨rfl, hxy ▸ hne, hxy ▸ harr⟩⟩),
          fun _ _ _ h => by simp at h⟩)
        2 (hUnch_card ▸ hnet_base)
      rw [Finset.card_singleton] at hbud1
      change St.card + 1 + 2 ≤ sent Z.ρ Z.s + 2 * (D.card + uncharged Z.ρ Z.s) at hbud1
      omega

private lemma fin5_other_two (r₀ r : Fin 5) (h0 : r ≠ r₀) (h1 : r ≠ finSucc r₀)
    (h2 : r ≠ finSucc (finSucc r₀)) :
    r = finPred r₀ ∨ r = finSucc (finSucc (finSucc r₀)) := by
  revert r₀ r h0 h1 h2; decide

private lemma fin5_nonadj_common_nbr (r₁ r₂ : Fin 5) (hne : r₁ ≠ r₂)
    (hnot : ¬ (r₂ = finSucc r₁ ∨ r₁ = finSucc r₂)) :
    ∃ rm : Fin 5, (rm = finSucc r₁ ∨ r₁ = finSucc rm) ∧ (rm = finSucc r₂ ∨ r₂ = finSucc rm) := by
  revert r₁ r₂ hne hnot; decide

private lemma fin5_other_two_sym (ry rw' : Fin 5) (h0 : rw' ≠ ry)
    (hnot : ¬ (rw' = finSucc ry ∨ rw' = finPred ry)) :
    rw' = finSucc (finSucc ry) ∨ rw' = finPred (finPred ry) := by
  revert ry rw' h0 hnot; decide

private lemma fin5_all_five (r0 r : Fin 5) :
    r = r0 ∨ r = finSucc r0 ∨ r = finSucc (finSucc r0) ∨ r = finPred r0 ∨ r = finPred (finPred r0) := by
  revert r0 r; decide

set_option maxHeartbeats 1600000 in
/-- **Case C of Proposition 4.2(2)** (TeX L1510–1637):
when `B = X = ∅`, `useLJ = true`, `H[J]` is connected, `J` is nonempty, and every vertex of `J`
has `deg_{H[J]} ≥ 3`, `PatchAccounting K C q J ∅ ∅` holds. -/
private lemma caseC_contradiction (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hq : q ∈ frontier K) (hqC : q ∉ C)
    (hTF : IsTriangleFree (compatGraph K C))
    (hJC : J ⊆ C) (hEven : Even J.card)
    (hND : NonDomination K (insert q C) C)
    (hs : IsSparseBarrier K q J true ∅ ∅)
    (hConn : ∀ u v : J, (unblockedGraph K {q} J).Reachable u v)
    (hJne : J.Nonempty)
    (hdeg3 : ∀ v : J, 3 ≤ (Finset.univ.filter (fun u : J => (unblockedGraph K {q} J).Adj v u)).card)
    (hnot : ¬ PatchAccounting K C q J ∅ ∅) : False := by
  classical
  have hJ : (J : Set (Fin d → ℝ)) ⊆ frontier K := fun _ hx => hC (hJC hx)
  have hqJ : q ∉ J := fun h => hqC (hJC h)
  have hQ : (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K := by simpa using hq
  have hdisC : Disjoint ({q} : Finset (Fin d → ℝ)) C := by simp [hqC]
  have hdisJ : Disjoint ({q} : Finset (Fin d → ℝ)) J := by simp [hqJ]
  have hTFJ : IsTriangleFree (compatGraph K J) := triangle_free_subset hJC hTF
  let H := unblockedGraph K {q} J
  let L := supportedUnblockedGraph K q J
  have hH_to_L : ∀ x y : J, H.Adj x y → L.Adj x y := fun x y hxy =>
    Or.inl ⟨hxy.1, hxy.2 q (Finset.mem_singleton_self q)⟩
  let degH : J → ℕ := fun v => (Finset.univ.filter (fun u : J => H.Adj v u)).card
  -- (1) Every vertex has `degH v ≤ 4`!
  have hdeg4 : ∀ v : J, degH v ≤ 4 := by
    intro v
    obtain ⟨Ω, bad, ho, hsub, hne, _, hMulti⟩ :=
      lemma_multi_neighbor_patch hd hK hQ hC hdisC hTF (nd_union_singleton hND) (hJC v.2) 1 one_pos
    obtain ⟨F, hF, ρ, t, htF, htΩ, hno_exc, hg0⟩ := not_patch_accounting_witness hnot ho hsub hne
    have hm := multi_neighbor_deg_bound hd hK hC hq hqC hTF hJC hEven hF hs
      v.2 hMulti ρ htF htΩ hno_exc hg0 (hdeg3 v)
    exact hm.1.trans hm.2.1
  -- (2) Ordered-edge property: for every `H.Adj i j`, ∃ `ZeroOrigin Z` transferring into `j` whose pentagon avoids `i`,
  -- with all incoming transfers to `Z.s` also from zero-gain inputs!
  have hord_edge : ∀ i j : J, H.Adj i j →
      ∃ (Z : ZeroOrigin K q J) (e : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)),
        e ∈ chargingArrows Z.ρ ∧ e.1 = Z.s ∧ e.2.2 = j.1 ∧
        (∀ x : J, shiftArrow K {q} J Z.F Z.s j.1 x.1 → x ≠ i) ∧ e.2.1 ≠ i.1 ∧
        (∀ e' ∈ chargingArrows Z.ρ, Z.ρ.termS e' = Z.s → gain Z.ρ e'.1 = 0) := by
    intro i j hij
    obtain ⟨Ω, hP, _⟩ := lemma_exclusive_patch hd hK hQ hC hdisC hTF (nd_union_singleton hND)
      (hJC i.2) (hJC j.2) hij.1 hij.2 1 one_pos
    by_contra hno; push_neg at hno
    apply hnot
    refine ⟨Ω, hP.1, hP.2.1, hP.2.2.1, fun F hF ρ => ?_⟩
    have hdg := lemma_midpoint_digraph hd hK hQ hJ hdisJ hTFJ hF
    let FΩ := F.filter (fun t => t ∈ Ω)
    let F_exc := FΩ.filter (fun t => ∃ u ∈ J, (t, u) ∈ exclusivePairs K C q J F Ω)
    let F_g1 := (FΩ \ F_exc).filter (fun t => 1 ≤ gain ρ t)
    let F_rest := (FΩ \ F_exc) \ F_g1
    -- Every `t ∈ F_rest` has `gain ρ t = 0`, `i, j` active, and a unique charging arrow `e_t` into `j` at `t`!
    have hex_chg : ∀ t ∈ F_rest,
        ∃ e ∈ chargingArrows ρ, ρ.termS e = t ∧ e.2.2 = j.1 ∧
          (∀ x : J, shiftArrow K {q} J F e.1 j.1 x.1 → x ≠ i) ∧ e.2.1 ≠ i.1 := by
      intro t ht
      have ht1 := Finset.mem_sdiff.mp ht
      have ht2 := Finset.mem_sdiff.mp ht1.1
      have htΩ := Finset.mem_filter.mp ht2.1
      have hno_exc : ∀ u ∈ J, (t, u) ∉ exclusivePairs K C q J F Ω := fun u hu h =>
        ht2.2 (Finset.mem_filter.mpr ⟨ht2.1, u, hu, h⟩)
      have hg0 : gain ρ t = 0 := by
        by_contra hne; exact ht1.2 (Finset.mem_filter.mpr ⟨ht1.1, by omega⟩)
      have hiW : i.1 ∈ activeSet K {q} J t := by
        by_contra hna; exact hno_exc i.1 i.2 ((patch_inactive_exclusive hJC i.2 j.2 hP htΩ.1 htΩ.2).1 hna)
      have hjW : j.1 ∈ activeSet K {q} J t := by
        by_contra hna; exact hno_exc j.1 j.2 ((patch_inactive_exclusive hJC i.2 j.2 hP htΩ.1 htΩ.2).2 hna)
      have hroles := patch_exclusions_roles hd hK hC hq hqC hTF hJC hF i.2 j.2 hij hP ρ htΩ.1 htΩ.2 hiW hjW
      have hjChg : ∃ e ∈ chargingArrows ρ, ρ.termS e = t ∧ e.2.2 = j.1 := by
        by_contra hUnch
        have h1 := two_uncharged_start_exclusion hd hK hC hq hqC hTF hJC hEven hF hs
          i.2 j.2 hij hP ρ htΩ.1 htΩ.2 hiW hjW hUnch
        omega
      obtain ⟨e, heC, het, hej⟩ := hjChg
      obtain ⟨hai, z, hzi, _, _, hzj_arr⟩ := hroles.2.2.2.2.2 e heC het hej
      have he1F := (selected_selectable e (Finset.mem_filter.mp heC).1).1
      refine ⟨e, heC, het, hej, fun x hxj => ?_, hai⟩
      have hxz : x = z := Subtype.ext (hdg.2.2.2.2.1 e.1 he1F j.1 x.1 z.1 hxj hzj_arr)
      exact hxz ▸ fun h => hzi (congrArg Subtype.val h)
    let F_s1 := F_rest.filter (fun t => ∃ e ∈ chargingArrows ρ, ρ.termS e = t ∧ e.2.2 = j.1 ∧ 1 ≤ gain ρ e.1)
    let F_s2 := F_rest \ F_s1
    -- Every `t ∈ F_s2` has `e` with `gain ρ e.1 = 0`, so by `hno`, `∃ e' ∈ chargingArrows ρ, ρ.termS e' = e.1 ∧ 1 ≤ gain ρ e'.1`!
    have hex_s2 : ∀ t ∈ F_s2,
        ∃ e ∈ chargingArrows ρ, ρ.termS e = t ∧ e.2.2 = j.1 ∧
          ∃ e' ∈ chargingArrows ρ, ρ.termS e' = e.1 ∧ 1 ≤ gain ρ e'.1 := by
      intro t ht
      obtain ⟨htR, htNS1⟩ := Finset.mem_sdiff.mp ht
      obtain ⟨e, heC, het, hej, hxz, hai⟩ := hex_chg t htR
      have hg_s0 : gain ρ e.1 = 0 := by
        by_contra hne; exact htNS1 (Finset.mem_filter.mpr ⟨htR, e, heC, het, hej, by omega⟩)
      have hsF : e.1 ∈ F := (selected_selectable e (Finset.mem_filter.mp heC).1).1
      have hsent1 : 1 ≤ sent ρ e.1 := Finset.one_le_card.mpr ⟨e, Finset.mem_filter.mpr ⟨heC, rfl⟩⟩
      by_contra hno'; push_neg at hno'
      obtain ⟨e', he'C, he't, hgne⟩ := hno ⟨F, hF, ρ, e.1, hsF, hg_s0, hsent1⟩ e heC rfl hej hxz hai
      have h0' : gain ρ e'.1 < 1 := hno' e heC het hej e' he'C he't
      exact hgne (by change gain ρ e'.1 = 0; omega)
    -- Now bound each of `F_exc`, `F_g1`, `F_s1`, `F_s2`!
    have hF_exc : F_exc.card ≤ (exclusivePairs K C q J F Ω).card := by
      have hex : ∀ t ∈ F_exc, ∃ u ∈ J, (t, u) ∈ exclusivePairs K C q J F Ω := fun t ht => (Finset.mem_filter.mp ht).2
      refine Finset.card_le_card_of_injOn
        (fun t => if h : t ∈ F_exc then (t, Classical.choose (hex t h)) else (t, 0)) ?_ ?_
      · intro t ht; have ht' := Finset.mem_coe.mp ht
        change (if h : t ∈ F_exc then (t, Classical.choose (hex t h)) else (t, 0)) ∈ exclusivePairs K C q J F Ω
        rw [dif_pos ht']; exact (Classical.choose_spec (hex t ht')).2
      · intro t₁ h1 t₂ h2 heq
        have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
        change (if h : t₁ ∈ F_exc then (t₁, Classical.choose (hex t₁ h)) else (t₁, 0)) =
          (if h : t₂ ∈ F_exc then (t₂, Classical.choose (hex t₂ h)) else (t₂, 0)) at heq
        rw [dif_pos h1', dif_pos h2'] at heq; exact congrArg Prod.fst heq
    let Fpos := F.filter (fun u => 1 ≤ gain ρ u)
    have hFpos_le : Fpos.card ≤ ∑ u ∈ F, gain ρ u := by
      calc Fpos.card = ∑ _u ∈ Fpos, (1 : ℕ) := by simp
        _ ≤ ∑ u ∈ Fpos, gain ρ u := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
        _ ≤ ∑ u ∈ F, gain ρ u := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hF_g1 : F_g1.card ≤ Fpos.card := Finset.card_le_card fun t ht =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1).1,
        (Finset.mem_filter.mp ht).2⟩
    have hF_s1 : F_s1.card ≤ Fpos.card := by
      have hex : ∀ t ∈ F_s1, ∃ e ∈ chargingArrows ρ, ρ.termS e = t ∧ e.2.2 = j.1 ∧ 1 ≤ gain ρ e.1 :=
        fun t ht => (Finset.mem_filter.mp ht).2
      refine Finset.card_le_card_of_injOn (fun t => if h : t ∈ F_s1 then (Classical.choose (hex t h)).1 else 0) ?_ ?_
      · intro t ht; have ht' := Finset.mem_coe.mp ht
        change (if h : t ∈ F_s1 then (Classical.choose (hex t h)).1 else 0) ∈ Fpos
        rw [dif_pos ht']
        have hsp := Classical.choose_spec (hex t ht')
        exact Finset.mem_filter.mpr ⟨(selected_selectable _ (Finset.mem_filter.mp hsp.1).1).1, hsp.2.2.2⟩
      · intro t₁ h1 t₂ h2 heq
        have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
        change (if h : t₁ ∈ F_s1 then (Classical.choose (hex t₁ h)).1 else 0) =
          (if h : t₂ ∈ F_s1 then (Classical.choose (hex t₂ h)).1 else 0) at heq
        rw [dif_pos h1', dif_pos h2'] at heq
        set e₁ := Classical.choose (hex t₁ h1'); set e₂ := Classical.choose (hex t₂ h2')
        have hs1 := Classical.choose_spec (hex t₁ h1'); have hs2 := Classical.choose_spec (hex t₂ h2')
        have he1F := (selected_selectable e₁ (Finset.mem_filter.mp hs1.1).1).1
        have ha1 := (selected_selectable e₁ (Finset.mem_filter.mp hs1.1).1).2.1
        have ha2 := (selected_selectable e₂ (Finset.mem_filter.mp hs2.1).1).2.1
        have h21 : e₁.2.1 = e₂.2.1 := hdg.2.2.2.1 e₁.1 he1F j.1 _ _ (hs1.2.2.1 ▸ ha1) (heq ▸ hs2.2.2.1 ▸ ha2)
        have he_eq : e₁ = e₂ := Prod.ext heq (Prod.ext h21 (hs1.2.2.1.trans hs2.2.2.1.symm))
        exact hs1.2.1.symm.trans ((congrArg ρ.termS he_eq).trans hs2.2.1)
    have hF_s2 : F_s2.card ≤ J.card * Fpos.card := by
      have hle : F_s2.card ≤ (Fpos ×ˢ J).card := by
        refine Finset.card_le_card_of_injOn
          (fun t => if h : t ∈ F_s2 then
            let e' := Classical.choose (Classical.choose_spec (hex_s2 t h)).2.2.2
            (e'.1, e'.2.1) else (0, 0)) ?_ ?_
        · intro t ht; have ht' := Finset.mem_coe.mp ht
          change (if h : t ∈ F_s2 then _ else (0, 0)) ∈ Fpos ×ˢ J
          rw [dif_pos ht']
          set e' := Classical.choose (Classical.choose_spec (hex_s2 t ht')).2.2.2
          have hsp' := Classical.choose_spec (Classical.choose_spec (hex_s2 t ht')).2.2.2
          have hsel' := selected_selectable e' (Finset.mem_filter.mp hsp'.1).1
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hsel'.1, hsp'.2.2⟩, (activeSet_mem_iff.mp hsel'.2.1.2.1).1⟩
        · intro t₁ h1 t₂ h2 heq
          have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
          change (if h : t₁ ∈ F_s2 then _ else (0, 0)) = (if h : t₂ ∈ F_s2 then _ else (0, 0)) at heq
          rw [dif_pos h1', dif_pos h2'] at heq
          set e₁ := Classical.choose (hex_s2 t₁ h1'); set e₂ := Classical.choose (hex_s2 t₂ h2')
          have hs1 := Classical.choose_spec (hex_s2 t₁ h1'); have hs2 := Classical.choose_spec (hex_s2 t₂ h2')
          set e₁' := Classical.choose hs1.2.2.2; set e₂' := Classical.choose hs2.2.2.2
          have hs1' := Classical.choose_spec hs1.2.2.2; have hs2' := Classical.choose_spec hs2.2.2.2
          have h1'F := (selected_selectable e₁' (Finset.mem_filter.mp hs1'.1).1).1
          have ha1' := (selected_selectable e₁' (Finset.mem_filter.mp hs1'.1).1).2.1
          have ha2' := (selected_selectable e₂' (Finset.mem_filter.mp hs2'.1).1).2.1
          change (e₁'.1, e₁'.2.1) = (e₂'.1, e₂'.2.1) at heq
          have heq1 : e₁'.1 = e₂'.1 := (Prod.mk.inj heq).1
          have heq2 : e₁'.2.1 = e₂'.2.1 := (Prod.mk.inj heq).2
          have heq3 : e₁'.2.2 = e₂'.2.2 := hdg.2.2.2.2.1 e₁'.1 h1'F e₁'.2.1 _ _ ha1' (heq1 ▸ heq2 ▸ ha2')
          have he'_eq : e₁' = e₂' := Prod.ext heq1 (Prod.ext heq2 heq3)
          have hes : e₁.1 = e₂.1 := hs1'.2.1.symm.trans ((congrArg ρ.termS he'_eq).trans hs2'.2.1)
          have h1F := (selected_selectable e₁ (Finset.mem_filter.mp hs1.1).1).1
          have ha1 := (selected_selectable e₁ (Finset.mem_filter.mp hs1.1).1).2.1
          have ha2 := (selected_selectable e₂ (Finset.mem_filter.mp hs2.1).1).2.1
          have h21 : e₁.2.1 = e₂.2.1 := hdg.2.2.2.1 e₁.1 h1F j.1 _ _ (hs1.2.2.1 ▸ ha1) (hes ▸ hs2.2.2.1 ▸ ha2)
          have he_eq : e₁ = e₂ := Prod.ext hes (Prod.ext h21 (hs1.2.2.1.trans hs2.2.2.1.symm))
          exact hs1.2.1.symm.trans ((congrArg ρ.termS he_eq).trans hs2.2.1)
      rw [Finset.card_product, mul_comm] at hle; exact hle
    have hsp1 : (FΩ \ F_exc).card + F_exc.card = FΩ.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ FΩ : F_exc ⊆ FΩ)
    have hsp2 : F_rest.card + F_g1.card = (FΩ \ F_exc).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ (FΩ \ F_exc) : F_g1 ⊆ FΩ \ F_exc)
    have hsp3 : F_s2.card + F_s1.card = F_rest.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ F_rest : F_s1 ⊆ F_rest)
    have hmul : (J.card + 2) * Fpos.card ≤ (J.card + 2) * ∑ u ∈ F, gain ρ u := Nat.mul_le_mul_left _ hFpos_le
    change FΩ.card ≤ (exclusivePairs K C q J F Ω).card + (J.card + 2) * ∑ t ∈ F, gain ρ t
    have hlin : FΩ.card ≤ F_exc.card + F_g1.card + F_s1.card + F_s2.card := by omega
    nlinarith
  -- Helper: given `hord_edge i j`, the pentagon `Pcyc` of `Z` contains `j` and AVOIDS `i`!
  have hord_pentagon : ∀ i j : J, H.Adj i j →
      ∃ (Z : ZeroOrigin K q J) (u v : J) (Pcyc : Finset J) (f : Fin 5 → J)
        (e : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)),
        u ≠ v ∧ Finset.univ.filter (fun x : J => x.1 ∈ inactiveSet K {q} J Z.s) = {u, v} ∧
        Pcyc = Finset.univ.image f ∧ Function.Injective f ∧
        (∀ r : Fin 5, shiftArrow K {q} J Z.F Z.s (f r).1 (f (finSucc r)).1) ∧
        e ∈ chargingArrows Z.ρ ∧ e.1 = Z.s ∧ e.2.2 = j.1 ∧
        j ∈ Pcyc ∧ i ∉ Pcyc ∧
        (∀ e' ∈ chargingArrows Z.ρ, Z.ρ.termS e' = Z.s → gain Z.ρ e'.1 = 0) := by
    intro i j hij
    obtain ⟨Z, e, heC, hes, hej, hxz, hai, hin0⟩ := hord_edge i j hij
    obtain ⟨u, v, Pcyc, f, _, _, _, huv, hDJ, _, _, _, _, _, hfinj, hPcyceq, hfarr, hSt_f, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      zero_origin_structure hd hK hJ hq hqJ hTFJ hEven hs Z
    have heSt : e ∈ (selectedArrows K q J Z.F ∅ ∅).filter (fun e => e.1 = Z.s) :=
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heC).1, hes⟩
    obtain ⟨r₀, he1, he2⟩ := hSt_f e heSt
    have hj_eq : j = f (finSucc r₀) := Subtype.ext (hej.symm.trans he2)
    have hjPcyc : j ∈ Pcyc := hPcyceq ▸ hj_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hdg := lemma_midpoint_digraph hd hK hQ hJ hdisJ hTFJ Z.hF
    have hi_not_Pcyc : i ∉ Pcyc := by
      intro hiPcyc
      obtain ⟨r, _, hri⟩ := Finset.mem_image.mp (hPcyceq ▸ hiPcyc)
      have hne0 : r ≠ r₀ := fun h => hai (he1.trans (congrArg (fun x => (f x).1) h.symm |>.trans (congrArg Subtype.val hri)))
      have hne1 : r ≠ finSucc r₀ := fun h => H.ne_of_adj hij (hri.symm.trans ((congrArg f h).trans hj_eq.symm))
      have hne2 : r ≠ finSucc (finSucc r₀) := fun h =>
        hxz (f (finSucc (finSucc r₀))) (hj_eq ▸ hfarr (finSucc r₀)) (h ▸ hri)
      -- On `Fin 5`, the remaining two indices are `finPred r₀` (adjacent to `f r₀`, forming triangle `i-j-f r₀`)
      -- and `finSucc (finSucc (finSucc r₀))` (adjacent to `f (finSucc (finSucc r₀))`, forming triangle `i-j-f (r₀+2)`)!
      have hcases : r = finPred r₀ ∨ r = finSucc (finSucc (finSucc r₀)) :=
        fin5_other_two r₀ r hne0 hne1 hne2
      rcases hcases with rfl | rfl
      · have h1 : H.Adj i (f r₀) := by
          have h := hfarr (finPred r₀); rw [finSucc_finPred_eq (by decide) r₀, hri] at h
          exact hdg.2.2.2.2.2 Z.s Z.hsF _ _ h
        have h2 : H.Adj (f r₀) j := hj_eq ▸ hdg.2.2.2.2.2 Z.s Z.hsF _ _ (hfarr r₀)
        exact hTFJ i (f r₀) j h1.1 h2.1 hij.1
      · have h1 : H.Adj j (f (finSucc (finSucc r₀))) := hj_eq ▸ hdg.2.2.2.2.2 Z.s Z.hsF _ _ (hfarr (finSucc r₀))
        have h2 : H.Adj (f (finSucc (finSucc r₀))) i := hri ▸ hdg.2.2.2.2.2 Z.s Z.hsF _ _ (hfarr (finSucc (finSucc r₀)))
        exact hTFJ i j (f (finSucc (finSucc r₀))) hij.1 h1.1 (compat_symm h2.1)
    exact ⟨Z, u, v, Pcyc, f, e, huv, hDJ, hPcyceq, hfinj, hfarr, heC, hes, hej, hjPcyc, hi_not_Pcyc, hin0⟩
  -- (3) Choose a minimum-cardinality odd component `A_0` of `L - DJ(Z_0)` across all `ZeroOrigin`s!
  let IsOddCompOf (Z : ZeroOrigin K q J) (A : Finset J) : Prop :=
    let DJ := Finset.univ.filter (fun x : J => x.1 ∈ inactiveSet K {q} J Z.s)
    ∃ c : (L.induce {w : J | w ∉ DJ}).ConnectedComponent,
      Odd c.supp.ncard ∧ A = Finset.univ.filter (fun x : J => ∃ hx : x ∉ DJ,
        (L.induce {w : J | w ∉ DJ}).connectedComponentMk ⟨x, hx⟩ = c)
  have hex_min : ∃ n : ℕ, ∃ (Z : ZeroOrigin K q J) (A : Finset J), IsOddCompOf Z A ∧ A.card = n := by
    obtain ⟨v0, hv0⟩ := hJne
    have h3v0 : 3 ≤ (Finset.univ.filter (fun u : J => H.Adj ⟨v0, hv0⟩ u)).card := hdeg3 ⟨v0, hv0⟩
    have hposv0 : 0 < (Finset.univ.filter (fun u : J => H.Adj ⟨v0, hv0⟩ u)).card := by omega
    obtain ⟨w0, hw0⟩ := Finset.card_pos.mp hposv0
    obtain ⟨Z, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hord_pentagon ⟨v0, hv0⟩ w0 (Finset.mem_filter.mp hw0).2
    obtain ⟨_, _, _, _, U_Pcyc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hUO_odd, _, _, _, _, _, _, _, _, _⟩ :=
      zero_origin_structure hd hK hJ hq hqJ hTFJ hEven hs Z
    let DJ := Finset.univ.filter (fun x : J => x.1 ∈ inactiveSet K {q} J Z.s)
    let A := Finset.univ.filter (fun x : J => ∃ hx : x ∉ DJ, (L.induce {w : J | w ∉ DJ}).connectedComponentMk ⟨x, hx⟩ = U_Pcyc)
    exact ⟨A.card, Z, A, ⟨U_Pcyc, hUO_odd, rfl⟩, rfl⟩
  let minCard := Nat.find hex_min
  have hmin_spec : ∃ (Z : ZeroOrigin K q J) (A : Finset J), IsOddCompOf Z A ∧ A.card = minCard := Nat.find_spec hex_min
  have hmin_le : ∀ (Z : ZeroOrigin K q J) (A : Finset J), IsOddCompOf Z A → minCard ≤ A.card :=
    fun Z A hA => Nat.find_min' hex_min ⟨Z, A, hA, rfl⟩
  obtain ⟨Z0, A0, ⟨cA0, hcA0_odd, hA0_def⟩, hA0_card⟩ := hmin_spec
  obtain ⟨u0, v0, Pcyc0, f0, U_Pcyc0, U_P0, _, hu0v0, hD0_eq, hsup0, _, _, _, _, hf0inj, hPcyc0eq, hf0arr, _, hPcyc0_ND, hPcyc0_cc, hUP0_ne, hUPcyc0_odd, hUP0_odd, hOnly0, _, _, _, _, _, _, _⟩ :=
    zero_origin_structure hd hK hJ hq hqJ hTFJ hEven hs Z0
  let D0 := Finset.univ.filter (fun x : J => x.1 ∈ inactiveSet K {q} J Z0.s)
  let Grem0 := L.induce {w : J | w ∉ D0}
  -- Let `cN0` be the OTHER odd component of `Grem0` (`cA0 ≠ cN0`), and `N0` its vertex set
  have hcA0_cases : cA0 = U_Pcyc0 ∨ cA0 = U_P0 := hOnly0 cA0 hcA0_odd
  let cN0 : Grem0.ConnectedComponent := if cA0 = U_Pcyc0 then U_P0 else U_Pcyc0
  have hcN0_odd : Odd cN0.supp.ncard := by
    dsimp only [cN0]; split_ifs
    · exact hUP0_odd
    · exact hUPcyc0_odd
  have hcA0_ne_cN0 : cA0 ≠ cN0 := by
    dsimp only [cN0]; rcases hcA0_cases with h | h
    · rw [if_pos h, h]; exact hUP0_ne
    · rw [if_neg (h ▸ hUP0_ne.symm), h]; exact hUP0_ne.symm
  let N0 : Finset J := Finset.univ.filter (fun x : J => ∃ hx : x ∉ D0, Grem0.connectedComponentMk ⟨x, hx⟩ = cN0)
  have hcomp_card_eq : ∀ (c : Grem0.ConnectedComponent),
      c.supp.ncard = (Finset.univ.filter (fun x : J => ∃ hx : x ∉ D0, Grem0.connectedComponentMk ⟨x, hx⟩ = c)).card := by
    intro c
    have hbij : (Finset.univ.filter (fun x : J => ∃ hx : x ∉ D0, Grem0.connectedComponentMk ⟨x, hx⟩ = c)).card =
        (Finset.univ.filter (fun w : {w : J // w ∉ D0} => Grem0.connectedComponentMk w = c)).card := by
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2.choose⟩) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.choose_spec⟩
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro w hw; exact ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, (Finset.mem_filter.mp hw).2⟩, rfl⟩
    rw [hbij, ← Set.ncard_coe_finset]
    congr 1; ext w
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  have hA0_odd : Odd A0.card := by rw [hA0_def, ← hcomp_card_eq cA0]; exact hcA0_odd
  have hN0_odd : Odd N0.card := by rw [← hcomp_card_eq cN0]; exact hcN0_odd
  have hA0_ne : A0.Nonempty := Finset.card_pos.mp (by rcases hA0_odd with ⟨m, hm⟩; omega)
  have hN0_ne : N0.Nonempty := Finset.card_pos.mp (by rcases hN0_odd with ⟨m, hm⟩; omega)
  have hA0_disj_D0 : Disjoint A0 D0 := Finset.disjoint_left.mpr fun x hxA hxD => by
    rw [hA0_def] at hxA; exact (Finset.mem_filter.mp hxA).2.choose hxD
  have hN0_disj_D0 : Disjoint N0 D0 := Finset.disjoint_left.mpr fun x hxN hxD =>
    (Finset.mem_filter.mp hxN).2.choose hxD
  have hA0_disj_N0 : Disjoint A0 N0 := Finset.disjoint_left.mpr fun x hxA hxN => by
    rw [hA0_def] at hxA
    obtain ⟨hx1, hc1⟩ := (Finset.mem_filter.mp hxA).2
    obtain ⟨hx2, hc2⟩ := (Finset.mem_filter.mp hxN).2
    exact hcA0_ne_cN0 (hc1.symm.trans hc2)
  have hA0_bdry : ∀ a ∈ A0, ∀ b : J, L.Adj a b → b ∈ A0 ∨ b ∈ D0 := by
    intro a ha b hab
    by_cases hbD : b ∈ D0
    · exact Or.inr hbD
    · left; rw [hA0_def] at ha ⊢
      obtain ⟨haND, hca⟩ := (Finset.mem_filter.mp ha).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbD, ?_⟩
      have hadj : Grem0.Adj ⟨a, haND⟩ ⟨b, hbD⟩ := hab
      exact (cc_adj hadj).symm.trans hca
  have hN0_bdry : ∀ a ∈ N0, ∀ b : J, L.Adj a b → b ∈ N0 ∨ b ∈ D0 := by
    intro a ha b hab
    by_cases hbD : b ∈ D0
    · exact Or.inr hbD
    · left
      obtain ⟨haND, hca⟩ := (Finset.mem_filter.mp ha).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbD, ?_⟩
      have hadj : Grem0.Adj ⟨a, haND⟩ ⟨b, hbD⟩ := hab
      exact (cc_adj hadj).symm.trans hca
  have hD0_eq' : D0 = {u0, v0} := hD0_eq
  -- Since `H` is connected and `N0` is nonempty & disjoint from `D0`, some `y ∈ D0` has an `H`-neighbor in `N0`!
  have hex_y_N0 : ∃ y ∈ D0, ∃ w ∈ N0, H.Adj y w := by
    obtain ⟨w0, hw0⟩ := hN0_ne
    have hu0D : u0 ∈ D0 := hD0_eq' ▸ Finset.mem_insert_self _ _
    obtain ⟨p⟩ := hConn w0 u0
    -- First vertex along walk `p` that leaves `N0` must be in `D0`!
    have hstep : ∀ (a b : J) (p : H.Walk a b), a ∈ N0 → b ∉ N0 → ∃ y ∈ D0, ∃ w ∈ N0, H.Adj y w := by
      intro a b p; induction p with
      | nil => intro ha hb; exact False.elim (hb ha)
      | @cons x y' z hadj rest ih =>
        intro hx hz
        by_cases hyN : y' ∈ N0
        · exact ih hyN hz
        · have hyD : y' ∈ D0 := (hN0_bdry x hx y' (hH_to_L _ _ hadj)).resolve_left hyN
          exact ⟨y', hyD, x, hx, hadj.symm⟩
    exact hstep w0 u0 p hw0 (fun h => Finset.disjoint_left.mp hN0_disj_D0 h hu0D)
  obtain ⟨y, hyD0, wN0, hwN0, hywN0⟩ := hex_y_N0
  let z : J := if y = u0 then v0 else u0
  have hy_uv : y = u0 ∨ y = v0 := by simpa [hD0_eq'] using hyD0
  have hyz_ne : y ≠ z := by
    dsimp only [z]; rcases hy_uv with h | h
    · rw [if_pos h, h]; exact hu0v0
    · rw [if_neg (h ▸ hu0v0.symm), h]; exact hu0v0.symm
  have hD0_yz : D0 = {y, z} := by
    dsimp only [z]; rcases hy_uv with h | h
    · rw [if_pos h, h]; exact hD0_eq'
    · rw [if_neg (h ▸ hu0v0.symm), h, Finset.pair_comm]; exact hD0_eq'
  have hzD0 : z ∈ D0 := hD0_yz ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
  have hL_yz : L.Adj y z := by
    dsimp only [z]; rcases hy_uv with h | h
    · rw [if_pos h, h]; exact Or.inr hsup0
    · rw [if_neg (h ▸ hu0v0.symm), h]; exact SimpleGraph.Adj.symm (G := L) (Or.inr hsup0)
  have hCompat_yz : AreCompatible K y.1 z.1 := by
    rcases hL_yz with h1 | h2
    · exact h1.1
    · obtain ⟨hne, dir, h1, h2, _⟩ := h2
      exact ⟨hne, dir, h1, h2⟩
  -- (4) **THE CLAIM**: Every `ZeroOrigin` whose pentagon meets `A0` has `y ∈ DJ` AND (`DJ ≠ D0 → ∀ w ∈ N0, ¬ L.Adj z w`)!
  have hClaim : ∀ (Z : ZeroOrigin K q J),
      let DJ := Finset.univ.filter (fun x : J => x.1 ∈ inactiveSet K {q} J Z.s)
      ∀ (Pcyc : Finset J), (∃ (f : Fin 5 → J), Function.Injective f ∧ Pcyc = Finset.univ.image f ∧
        ∀ r : Fin 5, shiftArrow K {q} J Z.F Z.s (f r).1 (f (finSucc r)).1) →
      (Pcyc ∩ A0).Nonempty →
      y ∈ DJ ∧ (DJ ≠ D0 → ∀ w ∈ N0, ¬ L.Adj z w) := by
    intro Z DJ Pcyc ⟨fP, hfPinj, hPcyceq, hfParr⟩ hPcycA0
    obtain ⟨u', v', Pcyc', f', U_Pcyc', U_P', mate', hu'v', hDJ_eq, hsup', _, _, _, hStExt4,
      hf'inj, hPcyc'eq, hf'arr, hSt'_f, hPcyc'_ND, hPcyc'_cc, hUP'_ne, hUPcyc'_odd, hUP'_odd, _,
      hinv', hDfix', hadj', hfix', hmatePcyc', hBdryCap, _⟩ :=
      zero_origin_structure hd hK hJ hq hqJ hTFJ hEven hs Z
    have hDJ_eq' : DJ = {u', v'} := hDJ_eq
    -- First show `Pcyc = Pcyc'` (both are the unique odd cycle of `Z`!)
    have hdg' := lemma_midpoint_digraph hd hK hQ hJ hdisJ hTFJ Z.hF
    have hPcyc_eq_Pcyc' : Pcyc = Pcyc' := by
      have hu'm : u' ∈ DJ := hDJ_eq' ▸ Finset.mem_insert_self u' {v'}
      have hDne' : (inactiveSet K {q} J Z.s).Nonempty := ⟨u'.1, (Finset.mem_filter.mp hu'm).2⟩
      have h5_sel : ∀ r : Fin 5, (Z.s, (fP r).1, (fP (finSucc r)).1) ∈ (selectedArrows K q J Z.F ∅ ∅).filter (fun e => e.1 = Z.s) := by
        intro r
        have hpred := hfParr (finPred r); rw [finSucc_finPred_eq (by decide) r] at hpred
        have hsel : isSelectableArrow K {q} J Z.F Z.s (fP r).1 (fP (finSucc r)).1 :=
          ⟨Z.hsF, hfParr r, ⟨(fP (finPred r)).1, fun h => by have := hfPinj (Subtype.ext h); fin_cases r <;> simp [finPred, finSucc] at this, hpred⟩,
           ⟨(fP (finSucc (finSucc r))).1, fun h => by have := hfPinj (Subtype.ext h); fin_cases r <;> simp [finSucc] at this, hfParr (finSucc r)⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Z.hsF, Finset.mem_product.mpr ⟨(fP r).2, (fP (finSucc r)).2⟩⟩,
          hsel, hDne', 5, fP, r, ⟨⟨2, rfl⟩, by decide, hfPinj, fun l => hdg'.2.2.2.2.2 Z.s Z.hsF _ _ (hfParr l)⟩,
          hfParr, rfl, rfl, ⟨Finset.notMem_empty _, Finset.notMem_empty _, fun h => Finset.notMem_empty _ h.1, fun h => Finset.notMem_empty _ h.1⟩⟩, rfl⟩
      have hsub : Pcyc ⊆ Pcyc' := fun x hx => by
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hPcyceq ▸ hx)
        obtain ⟨r', hr', _⟩ := hSt'_f _ (h5_sel r)
        exact hPcyc'eq ▸ (Subtype.ext hr' : fP r = f' r') ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact Finset.eq_of_subset_of_card_le hsub (by
        rw [hPcyceq, hPcyc'eq, Finset.card_image_of_injective _ hfPinj, Finset.card_image_of_injective _ hf'inj])
    rw [hPcyc_eq_Pcyc'] at hPcycA0
    let Grem' := L.induce {w : J | w ∉ DJ}
    have hL_u'v' : L.Adj u' v' := Or.inr hsup'
    by_cases hmeet : (DJ ∩ A0).Nonempty
    · -- Subcase 1: `DJ` meets `A0`! Pure graph-theory minimality of `A0`!
      have hDJ_ne_D0 : DJ ≠ D0 := fun h => by
        obtain ⟨a, ha⟩ := hmeet
        exact Finset.disjoint_left.mp hA0_disj_D0 (Finset.mem_inter.mp ha).2 (h ▸ (Finset.mem_inter.mp ha).1)
      have hDJ_sub_AD : DJ ⊆ A0 ∪ D0 := by
        obtain ⟨a, ha⟩ := hmeet
        obtain ⟨haD, haA⟩ := Finset.mem_inter.mp ha
        have ha_uv : a = u' ∨ a = v' := by simpa [hDJ_eq'] using haD
        intro x hx
        have hx_uv : x = u' ∨ x = v' := by simpa [hDJ_eq'] using hx
        rcases ha_uv with ha_eq | ha_eq <;> rcases hx_uv with hx_eq | hx_eq
        · rw [hx_eq, ← ha_eq]; exact Finset.mem_union_left _ haA
        · rw [hx_eq]
          rcases hA0_bdry u' (ha_eq ▸ haA) v' hL_u'v' with h1 | h2
          · exact Finset.mem_union_left _ h1
          · exact Finset.mem_union_right _ h2
        · rw [hx_eq]
          rcases hA0_bdry v' (ha_eq ▸ haA) u' hL_u'v'.symm with h1 | h2
          · exact Finset.mem_union_left _ h1
          · exact Finset.mem_union_right _ h2
        · rw [hx_eq, ← ha_eq]; exact Finset.mem_union_left _ haA
      have hN0_disj_DJ : Disjoint N0 DJ := Finset.disjoint_left.mpr fun x hxN hxD => by
        rcases Finset.mem_union.mp (hDJ_sub_AD hxD) with hA | hD
        · exact Finset.disjoint_left.mp hA0_disj_N0 hA hxN
        · exact Finset.disjoint_left.mp hN0_disj_D0 hxN hD
      -- Helper: if some `w_keep ∈ D0 \ DJ` has an `L`-neighbor in `N0`, contradiction with minimality of `A0`!
      have hno_keep : ∀ w_keep ∈ D0, w_keep ∉ DJ → (∃ w ∈ N0, L.Adj w_keep w) → False := by
        intro w_keep hwkD0 hwkNDJ ⟨w1, hw1N0, hwk_w1⟩
        have hw1NDJ : w1 ∉ DJ := fun h => Finset.disjoint_left.mp hN0_disj_DJ hw1N0 h
        let U_big := Grem'.connectedComponentMk ⟨w1, hw1NDJ⟩
        -- All of `N0 ∪ (D0 \ DJ)` lies in `U_big`!
        have hN0_in_Ubig : ∀ w ∈ N0, ∀ hwND : w ∉ DJ, Grem'.connectedComponentMk ⟨w, hwND⟩ = U_big := by
          intro w hwN0 hwND
          obtain ⟨hwND0, hcw⟩ := (Finset.mem_filter.mp hwN0).2
          obtain ⟨hw1ND0, hcw1⟩ := (Finset.mem_filter.mp hw1N0).2
          have hreach0 : Grem0.Reachable ⟨w, hwND0⟩ ⟨w1, hw1ND0⟩ := SimpleGraph.ConnectedComponent.exact (hcw.trans hcw1.symm)
          obtain ⟨p⟩ := hreach0
          have hlift : ∀ (a b : {x : J // x ∉ D0}), Grem0.Walk a b → a.1 ∈ N0 →
              ∀ (ha : a.1 ∉ DJ) (hb : b.1 ∉ DJ), Grem'.Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
            intro a b p; induction p with
            | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
            | @cons x y' z hadj rest ih =>
              intro hxN hxND hzND
              have hyN : y'.1 ∈ N0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y'.2,
                (cc_adj hadj).symm.trans (Finset.mem_filter.mp hxN).2.choose_spec⟩
              have hyND : y'.1 ∉ DJ := fun h => Finset.disjoint_left.mp hN0_disj_DJ hyN h
              exact (SimpleGraph.Adj.reachable (show Grem'.Adj ⟨x.1, hxND⟩ ⟨y'.1, hyND⟩ from hadj)).trans (ih hyN hyND hzND)
          exact SimpleGraph.ConnectedComponent.eq.mpr (hlift _ _ p hwN0 hwND hw1NDJ)
        have hD0_in_Ubig : ∀ d0 ∈ D0, ∀ hdND : d0 ∉ DJ, Grem'.connectedComponentMk ⟨d0, hdND⟩ = U_big := by
          intro d0 hd0 hdND
          have hwkU : Grem'.connectedComponentMk ⟨w_keep, hwkNDJ⟩ = U_big :=
            cc_adj (show Grem'.Adj ⟨w_keep, hwkNDJ⟩ ⟨w1, hw1NDJ⟩ from hwk_w1)
          by_cases hdeq : d0 = w_keep
          · subst hdeq; exact hwkU
          · have hadj : L.Adj d0 w_keep := by
              have h1 : d0 = y ∨ d0 = z := by simpa [hD0_yz] using hd0
              have h2 : w_keep = y ∨ w_keep = z := by simpa [hD0_yz] using hwkD0
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
              · exact False.elim (hdeq rfl)
              · exact hL_yz
              · exact hL_yz.symm
              · exact False.elim (hdeq rfl)
            exact (cc_adj (show Grem'.Adj ⟨d0, hdND⟩ ⟨w_keep, hwkNDJ⟩ from hadj)).trans hwkU
        -- Any odd component `c ≠ U_big` of `Grem'` MUST be contained in `A0`!
        have hother_in_A0 : ∀ c : Grem'.ConnectedComponent, Odd c.supp.ncard → c ≠ U_big →
            (Finset.univ.filter (fun x : J => ∃ hx : x ∉ DJ, Grem'.connectedComponentMk ⟨x, hx⟩ = c)) ⊆ A0 := by
          intro c hcOdd hcne x hx
          by_contra hxNA0
          obtain ⟨hxNDJ, hcx⟩ := (Finset.mem_filter.mp hx).2
          have hxND0 : x ∉ D0 := fun h => hcne (hcx.symm.trans (hD0_in_Ubig x h hxNDJ))
          let c0 := Grem0.connectedComponentMk ⟨x, hxND0⟩
          have hc0_ne_A0 : c0 ≠ cA0 := fun h => hxNA0 (hA0_def ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxND0, h⟩)
          have hc0_ne_N0 : c0 ≠ cN0 := fun h =>
            hcne (hcx.symm.trans (hN0_in_Ubig x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxND0, h⟩) hxNDJ))
          -- Then `c0` is an EVEN component of `Grem0` completely disjoint from `A0 ∪ D0 ⊇ DJ`, so `c = c0`!
          have hc0_even : Even c0.supp.ncard := by
            by_contra hnotEv
            rcases hOnly0 c0 (Nat.not_even_iff_odd.mp hnotEv) with h | h
            · rcases hcA0_cases with hA | hA
              · exact hc0_ne_A0 (h.trans hA.symm)
              · exact hc0_ne_N0 (by dsimp only [cN0]; rw [if_neg (hA ▸ hUP0_ne.symm)]; exact h)
            · rcases hcA0_cases with hA | hA
              · exact hc0_ne_N0 (by dsimp only [cN0]; rw [if_pos hA]; exact h)
              · exact hc0_ne_A0 (h.trans hA.symm)
          -- Show `Vc(c) = Vc0(c0)` (same vertex set!), contradicting `Odd c` vs `Even c0`!
          have hsame : ∀ a : J, (∃ ha : a ∉ DJ, Grem'.connectedComponentMk ⟨a, ha⟩ = c) ↔
              (∃ ha0 : a ∉ D0, Grem0.connectedComponentMk ⟨a, ha0⟩ = c0) := by
            intro a; constructor
            · rintro ⟨haNDJ, hca⟩
              have hreach : Grem'.Reachable ⟨a, haNDJ⟩ ⟨x, hxNDJ⟩ := SimpleGraph.ConnectedComponent.exact (hca.trans hcx.symm)
              obtain ⟨p⟩ := hreach
              have hstep' : ∀ (p1 p2 : {w : J // w ∉ DJ}), Grem'.Walk p1 p2 →
                  Grem'.connectedComponentMk p1 = c → ∀ (hp2 : p2.1 ∉ D0),
                  ∃ ha0 : p1.1 ∉ D0, Grem0.Reachable ⟨p1.1, ha0⟩ ⟨p2.1, hp2⟩ := by
                intro p1 p2 p; induction p with
                | nil => intro _ hp2; exact ⟨hp2, SimpleGraph.Reachable.refl _⟩
                | @cons v1 v2 v3 hadj rest ih =>
                  intro hv1c hv3
                  have hv1D0 : v1.1 ∉ D0 := fun h => hcne (hv1c.symm.trans (hD0_in_Ubig v1.1 h v1.2))
                  have hv2c : Grem'.connectedComponentMk v2 = c := (cc_adj hadj).symm.trans hv1c
                  obtain ⟨hv2D0, hr⟩ := ih hv2c hv3
                  exact ⟨hv1D0, (SimpleGraph.Adj.reachable (show Grem0.Adj ⟨v1.1, hv1D0⟩ ⟨v2.1, hv2D0⟩ from hadj)).trans hr⟩
              obtain ⟨ha0, hr0⟩ := hstep' _ _ p hca hxND0
              exact ⟨ha0, SimpleGraph.ConnectedComponent.eq.mpr hr0⟩
            · rintro ⟨haND0, hca0⟩
              have hreach0 : Grem0.Reachable ⟨a, haND0⟩ ⟨x, hxND0⟩ := SimpleGraph.ConnectedComponent.exact hca0
              obtain ⟨p⟩ := hreach0
              have hstep0 : ∀ (p1 p2 : {w : J // w ∉ D0}), Grem0.Walk p1 p2 →
                  Grem0.connectedComponentMk p1 = c0 → ∀ (hp2 : p2.1 ∉ DJ),
                  ∃ haJ : p1.1 ∉ DJ, Grem'.Reachable ⟨p1.1, haJ⟩ ⟨p2.1, hp2⟩ := by
                intro p1 p2 p; induction p with
                | nil => intro _ hp2; exact ⟨hp2, SimpleGraph.Reachable.refl _⟩
                | @cons v1 v2 v3 hadj rest ih =>
                  intro hv1c hv3
                  have hv1DJ : v1.1 ∉ DJ := fun h => by
                    rcases Finset.mem_union.mp (hDJ_sub_AD h) with hA | hD
                    · rw [hA0_def] at hA; exact hc0_ne_A0 (hv1c.symm.trans (Finset.mem_filter.mp hA).2.choose_spec)
                    · exact v1.2 hD
                  have hv2c : Grem0.connectedComponentMk v2 = c0 := (cc_adj hadj).symm.trans hv1c
                  obtain ⟨hv2DJ, hr⟩ := ih hv2c hv3
                  exact ⟨hv1DJ, (SimpleGraph.Adj.reachable (show Grem'.Adj ⟨v1.1, hv1DJ⟩ ⟨v2.1, hv2DJ⟩ from hadj)).trans hr⟩
              obtain ⟨haJ, hrJ⟩ := hstep0 _ _ p hca0 hxNDJ
              exact ⟨haJ, (SimpleGraph.ConnectedComponent.eq.mpr hrJ).trans hcx⟩
          have hcard_eq' : c.supp.ncard = c0.supp.ncard := by
            have h1 : c.supp.ncard = (Finset.univ.filter (fun a : J => ∃ ha : a ∉ DJ, Grem'.connectedComponentMk ⟨a, ha⟩ = c)).card := by
              have hbij : (Finset.univ.filter (fun a : J => ∃ ha : a ∉ DJ, Grem'.connectedComponentMk ⟨a, ha⟩ = c)).card =
                  (Finset.univ.filter (fun w : {w : J // w ∉ DJ} => Grem'.connectedComponentMk w = c)).card := by
                refine Finset.card_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).2.choose⟩)
                  (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.choose_spec⟩)
                  (fun _ _ _ _ h => congrArg Subtype.val h)
                  (fun w hw => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, (Finset.mem_filter.mp hw).2⟩, rfl⟩)
              rw [hbij, ← Set.ncard_coe_finset]
              congr 1; ext w
              simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [h1, hcomp_card_eq c0]; congr 1; ext a; simp [hsame a]
          exact Nat.not_even_iff_odd.mpr (hcard_eq' ▸ hcOdd) hc0_even
        -- One of `U_Pcyc'`, `U_P'` is ≠ `U_big` → contained in `A0 \ DJ`, strictly smaller than `A0`!
        have hex_small : ∃ c : Grem'.ConnectedComponent, Odd c.supp.ncard ∧ c ≠ U_big := by
          by_cases h1 : U_Pcyc' = U_big
          · exact ⟨U_P', hUP'_odd, fun h => hUP'_ne (h1.trans h.symm)⟩
          · exact ⟨U_Pcyc', hUPcyc'_odd, h1⟩
        obtain ⟨cS, hcS_odd, hcS_ne⟩ := hex_small
        let AS := Finset.univ.filter (fun x : J => ∃ hx : x ∉ DJ, Grem'.connectedComponentMk ⟨x, hx⟩ = cS)
        have hAS_sub : AS ⊆ A0 := hother_in_A0 cS hcS_odd hcS_ne
        obtain ⟨a0, ha0⟩ := hmeet
        have ha0_not_AS : a0 ∉ AS := fun h => (Finset.mem_filter.mp h).2.choose (Finset.mem_inter.mp ha0).1
        have hAS_lt : AS.card < A0.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAS_sub, fun heq => ha0_not_AS (heq ▸ (Finset.mem_inter.mp ha0).2)⟩)
        have hmin := hmin_le Z AS ⟨cS, hcS_odd, rfl⟩
        omega
      -- Conclude both `y ∈ DJ` AND `∀ w ∈ N0, ¬ L.Adj z w` from `hno_keep`!
      have hyDJ : y ∈ DJ := by
        by_contra hyN
        exact hno_keep y hyD0 hyN ⟨wN0, hwN0, hH_to_L _ _ hywN0⟩
      refine ⟨hyDJ, fun _ w hwN0 hzw => ?_⟩
      have hzNDJ : z ∉ DJ := by
        intro hzDJ
        have hsub : D0 ⊆ DJ := fun x hx => by
          rcases (by simpa [hD0_yz] using hx : x = y ∨ x = z) with rfl | rfl
          · exact hyDJ
          · exact hzDJ
        have heq : D0 = DJ := Finset.eq_of_subset_of_card_le hsub (by rw [hD0_yz, hDJ_eq', Finset.card_pair hyz_ne, Finset.card_pair hu'v'])
        exact hDJ_ne_D0 heq.symm
      exact hno_keep z hzD0 hzNDJ ⟨w, hwN0, hzw⟩
    · -- Subcase 2: `DJ` is disjoint from `A0`!
      have hDJ_disj_A0 : Disjoint DJ A0 := Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.not_nonempty_iff_eq_empty.mp hmeet)
      by_cases hDJ_eq_D0 : DJ = D0
      · exact ⟨hDJ_eq_D0 ▸ hyD0, fun h => False.elim (h hDJ_eq_D0)⟩
      · -- Show `DJ ≠ D0` + `Disjoint DJ A0` is IMPOSSIBLE!
        exfalso
        -- Step 2a: `Pcyc' ⊆ A0 ∪ D0` (since `y, z` cannot be non-consecutive on the 5-cycle `f'` by triangle-freeness!)
        have hPcyc'_sub : Pcyc' ⊆ A0 ∪ D0 := by
          have hstep_adj : ∀ r : Fin 5, L.Adj (f' r) (f' (finSucc r)) := fun r =>
            hH_to_L _ _ (hdg'.2.2.2.2.2 Z.s Z.hsF _ _ (hf'arr r))
          -- Any two vertices of `Pcyc' \ D0` are connected along `f'` avoiding `D0`!
          have hno_nonadj : ∀ r₁ r₂ : Fin 5, f' r₁ ∈ D0 → f' r₂ ∈ D0 → r₁ ≠ r₂ →
              r₂ = finSucc r₁ ∨ r₁ = finSucc r₂ := by
            intro r₁ r₂ h1 h2 hne
            have h12 : (f' r₁ = y ∧ f' r₂ = z) ∨ (f' r₁ = z ∧ f' r₂ = y) := by
              have ha : f' r₁ = y ∨ f' r₁ = z := by simpa [hD0_yz] using h1
              have hb : f' r₂ = y ∨ f' r₂ = z := by simpa [hD0_yz] using h2
              rcases ha with ha | ha <;> rcases hb with hb | hb
              · exact False.elim (hne (hf'inj (ha.trans hb.symm)))
              · exact Or.inl ⟨ha, hb⟩
              · exact Or.inr ⟨ha, hb⟩
              · exact False.elim (hne (hf'inj (ha.trans hb.symm)))
            have hcomp : AreCompatible K (f' r₁).1 (f' r₂).1 := by
              rcases h12 with ⟨e1, e2⟩ | ⟨e1, e2⟩
              · rw [e1, e2]; exact hCompat_yz
              · rw [e1, e2]; exact compat_symm hCompat_yz
            by_contra hnotadj
            -- On `Fin 5`, two distinct non-consecutive indices share a common neighbor on `f'`!
            have hex_mid : ∃ rm : Fin 5, (rm = finSucc r₁ ∨ r₁ = finSucc rm) ∧ (rm = finSucc r₂ ∨ r₂ = finSucc rm) :=
              fin5_nonadj_common_nbr r₁ r₂ hne hnotadj
            obtain ⟨rm, hm1, hm2⟩ := hex_mid
            have ha1 : AreCompatible K (f' r₁).1 (f' rm).1 := by
              rcases hm1 with rfl | rfl
              · exact (hdg'.2.2.2.2.2 Z.s Z.hsF _ _ (hf'arr r₁)).1
              · exact compat_symm (hdg'.2.2.2.2.2 Z.s Z.hsF _ _ (hf'arr rm)).1
            have ha2 : AreCompatible K (f' rm).1 (f' r₂).1 := by
              rcases hm2 with rfl | rfl
              · exact compat_symm (hdg'.2.2.2.2.2 Z.s Z.hsF _ _ (hf'arr r₂)).1
              · exact (hdg'.2.2.2.2.2 Z.s Z.hsF _ _ (hf'arr rm)).1
            exact hTFJ (f' r₁) (f' rm) (f' r₂) ha1 ha2 hcomp
          -- Since `Pcyc'` meets `A0`, walk along `f'` in the direction avoiding `D0`!
          obtain ⟨a0, ha0⟩ := hPcycA0
          obtain ⟨ha0Pcyc, ha0A⟩ := Finset.mem_inter.mp ha0
          obtain ⟨r0, _, hr0⟩ := Finset.mem_image.mp (hPcyc'eq ▸ ha0Pcyc)
          have hr0A : f' r0 ∈ A0 := hr0.symm ▸ ha0A
          -- Walk forward or backward from `r0` to any `r` with `f' r ∉ D0`!
          have hwalk_A0 : ∀ r : Fin 5, f' r ∈ A0 → f' (finSucc r) ∈ A0 ∨ f' (finSucc r) ∈ D0 :=
            fun r hr => hA0_bdry (f' r) hr (f' (finSucc r)) (hstep_adj r)
          have hwalk_A0_bwd : ∀ r : Fin 5, f' (finSucc r) ∈ A0 → f' r ∈ A0 ∨ f' r ∈ D0 :=
            fun r hr => hA0_bdry (f' (finSucc r)) hr (f' r) (hstep_adj r).symm
          -- Propagate around `Fin 5`: at most 2 consecutive vertices of `f'` lie in `D0`, so every vertex of `f'` is in `A0 ∪ D0`!
          have hall : ∀ r : Fin 5, f' r ∈ A0 ∨ f' r ∈ D0 := by
            intro r
            -- Check whether `f' (finSucc r0) ∈ D0` or `f' (finPred r0) ∈ D0` etc. — case split on `r` relative to `r0`!
            have h0 : f' r0 ∈ A0 := hr0A
            have h0ND : f' r0 ∉ D0 := fun h => Finset.disjoint_left.mp hA0_disj_D0 h0 h
            -- Either all forward steps from `r0` to `r` stay in `A0`, OR we hit `D0` going forward;
            -- in the latter case, going backward from `r0` to `r` cannot ALSO hit `D0` (else `D0` has 2 non-consecutive vertices, OR 3 vertices)!
            -- Even simpler: prove for `k = 1, 2, 3, 4` by explicit step!
            have h1f := hwalk_A0 r0 h0
            have h1b : f' (finPred r0) ∈ A0 ∨ f' (finPred r0) ∈ D0 := by
              have h := hwalk_A0_bwd (finPred r0); rw [finSucc_finPred_eq (by decide) r0] at h; exact h h0
            have h2f : f' (finSucc (finSucc r0)) ∈ A0 ∨ f' (finSucc (finSucc r0)) ∈ D0 := by
              rcases h1f with h1A | h1D
              · exact hwalk_A0 _ h1A
              · -- `f' (r0+1) ∈ D0`: if `f' (r0-1) ∈ D0`, non-consecutive with `r0+1`!
                have hb1A : f' (finPred r0) ∈ A0 := h1b.resolve_right fun h => by
                  have hc := hno_nonadj (finSucc r0) (finPred r0) h1D h
                    (by fin_cases r0 <;> decide)
                  fin_cases r0 <;> simp [finSucc, finPred] at hc
                have hb2 : f' (finPred (finPred r0)) ∈ A0 ∨ f' (finPred (finPred r0)) ∈ D0 := by
                  have h := hwalk_A0_bwd (finPred (finPred r0)); rw [finSucc_finPred_eq (by decide) (finPred r0)] at h; exact h hb1A
                have hb2A : f' (finPred (finPred r0)) ∈ A0 := hb2.resolve_right fun h => by
                  have hc := hno_nonadj (finSucc r0) (finPred (finPred r0)) h1D h
                    (by fin_cases r0 <;> decide)
                  fin_cases r0 <;> simp [finSucc, finPred] at hc
                have hb3 : f' (finPred (finPred (finPred r0))) ∈ A0 ∨ f' (finPred (finPred (finPred r0))) ∈ D0 := by
                  have h := hwalk_A0_bwd (finPred (finPred (finPred r0)))
                  rw [finSucc_finPred_eq (by decide) (finPred (finPred r0))] at h; exact h hb2A
                have heq3 : finPred (finPred (finPred r0)) = finSucc (finSucc r0) := by fin_cases r0 <;> decide
                rwa [heq3] at hb3
            have h2b : f' (finPred (finPred r0)) ∈ A0 ∨ f' (finPred (finPred r0)) ∈ D0 := by
              rcases h1b with h1A | h1D
              · have h := hwalk_A0_bwd (finPred (finPred r0)); rw [finSucc_finPred_eq (by decide) (finPred r0)] at h; exact h h1A
              · have hf1A : f' (finSucc r0) ∈ A0 := h1f.resolve_right fun h => by
                  have hc := hno_nonadj (finPred r0) (finSucc r0) h1D h (by fin_cases r0 <;> decide)
                  fin_cases r0 <;> simp [finSucc, finPred] at hc
                have hf2A : f' (finSucc (finSucc r0)) ∈ A0 := (hwalk_A0 _ hf1A).resolve_right fun h => by
                  have hc := hno_nonadj (finPred r0) (finSucc (finSucc r0)) h1D h (by fin_cases r0 <;> decide)
                  fin_cases r0 <;> simp [finSucc, finPred] at hc
                have hf3 := hwalk_A0 _ hf2A
                have heq3 : finSucc (finSucc (finSucc r0)) = finPred (finPred r0) := by fin_cases r0 <;> decide
                rwa [heq3] at hf3
            have hcases : r = r0 ∨ r = finSucc r0 ∨ r = finSucc (finSucc r0) ∨ r = finPred r0 ∨ r = finPred (finPred r0) :=
              fin5_all_five r0 r
            rcases hcases with rfl | rfl | rfl | rfl | rfl
            · exact Or.inl h0
            · exact h1f
            · exact h2f
            · exact h1b
            · exact h2b
          intro x hx; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hPcyc'eq ▸ hx)
          rcases hall r with h1 | h2
          · exact Finset.mem_union_left _ h1
          · exact Finset.mem_union_right _ h2
        -- Step 2b: Every `a ∈ A0` lies in `U_Pcyc'` in `Grem'`!
        have hA0_in_UPcyc' : ∀ a ∈ A0, ∀ haN : a ∉ DJ, Grem'.connectedComponentMk ⟨a, haN⟩ = U_Pcyc' := by
          obtain ⟨a0, ha0⟩ := hPcycA0
          obtain ⟨ha0Pcyc, ha0A⟩ := Finset.mem_inter.mp ha0
          have ha0NDJ : a0 ∉ DJ := fun h => Finset.disjoint_left.mp hDJ_disj_A0 h ha0A
          intro a haA haN
          rw [hA0_def] at haA ha0A
          obtain ⟨haND0, hca⟩ := (Finset.mem_filter.mp haA).2
          obtain ⟨ha0ND0, hca0⟩ := (Finset.mem_filter.mp ha0A).2
          obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hca.trans hca0.symm)
          have hlift : ∀ (x1 x2 : {w : J // w ∉ D0}), Grem0.Walk x1 x2 → x1.1 ∈ A0 →
              ∀ (h1 : x1.1 ∉ DJ) (h2 : x2.1 ∉ DJ), Grem'.Reachable ⟨x1.1, h1⟩ ⟨x2.1, h2⟩ := by
            intro x1 x2 p; induction p with
            | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
            | @cons v1 v2 v3 hadj rest ih =>
              intro hv1A hv1ND hv3ND
              have hv2A : v2.1 ∈ A0 := hA0_def ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v2.2,
                (cc_adj hadj).symm.trans (Finset.mem_filter.mp (hA0_def ▸ hv1A)).2.choose_spec⟩
              have hv2ND : v2.1 ∉ DJ := fun h => Finset.disjoint_left.mp hDJ_disj_A0 h hv2A
              exact (SimpleGraph.Adj.reachable (show Grem'.Adj ⟨v1.1, hv1ND⟩ ⟨v2.1, hv2ND⟩ from hadj)).trans (ih hv2A hv2ND hv3ND)
          exact (SimpleGraph.ConnectedComponent.eq.mpr (hlift _ _ p (hA0_def ▸ haA) haN ha0NDJ)).trans (hPcyc'_cc a0 ha0Pcyc ha0NDJ)
        -- Step 2c: Apply `hBdryCap` to `D0, A0`!
        have hcap := hBdryCap D0 A0 hA0_disj_D0 hA0_bdry hDJ_disj_A0 hA0_in_UPcyc' hPcyc'_sub
        let St' := (selectedArrows K q J Z.F ∅ ∅).filter (fun e => e.1 = Z.s)
        let StExt' := St'.filter (fun e => ¬ isTwoVertexPath K {q} J Z.F (Z.ρ.termS e) e.2.2 e.2.1)
        let ExtOut' := StExt'.filter (fun e => (Z.ρ.extRole e).1 ∉ (A0 ∪ D0).image Subtype.val)
        -- Every `e ∈ ExtOut'` has an endpoint in `Pcyc' ∩ D0`!
        have hExtOut_touch : ∀ e ∈ ExtOut', ∃ r : Fin 5, e.2.1 = (f' r).1 ∧ e.2.2 = (f' (finSucc r)).1 ∧
            (f' r ∈ D0 ∨ f' (finSucc r) ∈ D0) := by
          intro e he
          obtain ⟨heExt, heOut⟩ := Finset.mem_filter.mp he
          obtain ⟨heSt, henc⟩ := Finset.mem_filter.mp heExt
          obtain ⟨heS, _⟩ := Finset.mem_filter.mp heSt
          obtain ⟨r, hr1, hr2⟩ := hSt'_f e heSt
          refine ⟨r, hr1, hr2, ?_⟩
          by_contra hboth; push_neg at hboth
          have hr1A : f' r ∈ A0 := (Finset.mem_union.mp (hPcyc'_sub (hPcyc'eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))).resolve_right hboth.1
          have hr2A : f' (finSucc r) ∈ A0 := (Finset.mem_union.mp (hPcyc'_sub (hPcyc'eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))).resolve_right hboth.2
          have hex := Z.ρ.ext_spec e heS henc
          let wJ : J := ⟨(Z.ρ.extRole e).1, hex.1⟩
          cases hrb : (Z.ρ.extRole e).2
          · simp only [hrb, ↓reduceIte] at hex
            have hH : H.Adj (f' (finSucc r)) wJ := SimpleGraph.Adj.symm (G := H)
              ⟨hr2 ▸ hex.2.2.2.2.2.1, hr2 ▸ hex.2.2.2.2.2.2.1⟩
            rcases hA0_bdry _ hr2A wJ (hH_to_L _ _ hH) with h1 | h2
            · exact heOut (Finset.mem_image_of_mem Subtype.val (Finset.mem_union_left _ h1))
            · exact heOut (Finset.mem_image_of_mem Subtype.val (Finset.mem_union_right _ h2))
          · simp only [hrb, Bool.true_eq_false, ↓reduceIte] at hex
            have hH : H.Adj (f' r) wJ := ⟨hr1 ▸ hex.2.2.2.2.2.1, hr1 ▸ hex.2.2.2.2.2.2.1⟩
            rcases hA0_bdry _ hr1A wJ (hH_to_L _ _ hH) with h1 | h2
            · exact heOut (Finset.mem_image_of_mem Subtype.val (Finset.mem_union_left _ h1))
            · exact heOut (Finset.mem_image_of_mem Subtype.val (Finset.mem_union_right _ h2))
        -- Bound `ExtOut'.card` by `#({r : Fin 5 | f' r ∈ D0 ∨ f' (finSucc r) ∈ D0})`!
        have hExtOut_le_idx : ExtOut'.card ≤ (Finset.univ.filter (fun r : Fin 5 => f' r ∈ D0 ∨ f' (finSucc r) ∈ D0)).card := by
          refine Finset.card_le_card_of_injOn
            (fun e => if h : e ∈ ExtOut' then Classical.choose (hExtOut_touch e h) else 0) ?_ ?_
          · intro e he; have he' := Finset.mem_coe.mp he
            change (if h : e ∈ ExtOut' then Classical.choose (hExtOut_touch e h) else 0) ∈ _
            rw [dif_pos he']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Classical.choose_spec (hExtOut_touch e he')).2.2⟩
          · intro e₁ h1 e₂ h2 heq
            have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
            change (if h : e₁ ∈ ExtOut' then Classical.choose (hExtOut_touch e₁ h) else 0) =
              (if h : e₂ ∈ ExtOut' then Classical.choose (hExtOut_touch e₂ h) else 0) at heq
            rw [dif_pos h1', dif_pos h2'] at heq
            have hs1 := Classical.choose_spec (hExtOut_touch e₁ h1'); have hs2 := Classical.choose_spec (hExtOut_touch e₂ h2')
            have ht1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1').1).1).2
            have ht2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2').1).1).2
            exact Prod.ext (ht1.trans ht2.symm)
              (Prod.ext (hs1.1.trans ((congrArg (fun r => (f' r).1) heq).trans hs2.1.symm))
                (hs1.2.1.trans ((congrArg (fun r => (f' (finSucc r)).1) heq).trans hs2.2.1.symm)))
        -- Helper: for any `w₁, w₂` with `D0 = {w₁, w₂}`, `w₁ ∈ Pcyc'`, `w₂ ∈ DJ` gives the parity contradiction on `A0 \ Pcyc'`!
        have h1_in_Pcyc_contra : ∀ w₁ w₂ : J, D0 = {w₁, w₂} → w₁ ∈ Pcyc' → w₂ ∈ DJ → False := by
          intro w₁ w₂ hD012 hw1Pcyc hw2DJ
          have hPcyc_inter_card : (Pcyc' ∩ A0).card = 4 := by
            have hsub : Pcyc' \ {w₁} = Pcyc' ∩ A0 := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_inter]
              constructor
              · rintro ⟨hxPcyc, hxw1⟩
                refine ⟨hxPcyc, (Finset.mem_union.mp (hPcyc'_sub hxPcyc)).resolve_right fun hxD => ?_⟩
                rcases (by simpa [hD012] using hxD : x = w₁ ∨ x = w₂) with hx1 | hx2
                · exact hxw1 hx1
                · exact hPcyc'_ND w₂ (hx2 ▸ hxPcyc) hw2DJ
              · rintro ⟨hxPcyc, hxA⟩
                exact ⟨hxPcyc, fun h => Finset.disjoint_left.mp hA0_disj_D0 (h ▸ hxA) (hD012 ▸ Finset.mem_insert_self _ _)⟩
            rw [← hsub, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hw1Pcyc),
              hPcyc'eq, Finset.card_image_of_injective _ hf'inj, Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
          let Arem := A0 \ Pcyc'
          have hArem_odd : Odd Arem.card := by
            have hsd : Arem.card + (Pcyc' ∩ A0).card = A0.card := by
              have h1 := Finset.card_sdiff_add_card_inter A0 Pcyc'
              rw [Finset.inter_comm] at h1; exact h1
            rcases hA0_odd with ⟨m, hm⟩; exact ⟨m - 2, by omega⟩
          have hArem_closed : ∀ x ∈ Arem, mate' x ∈ Arem ∧ mate' x ≠ x := by
            intro x hx
            obtain ⟨hxA, hxNPcyc⟩ := Finset.mem_sdiff.mp hx
            have hxNDJ : x ∉ DJ := fun h => Finset.disjoint_left.mp hDJ_disj_A0 h hxA
            have hne : mate' x ≠ x := by
              intro hfx
              rcases hfix' x hxNDJ hfx with h1 | h2
              · exact hxNPcyc h1
              · exact hUP'_ne ((hA0_in_UPcyc' x hxA hxNDJ).symm.trans h2)
            have hmNPcyc : mate' x ∉ Pcyc' := fun h => hxNPcyc (hinv' x ▸ hmatePcyc' (mate' x) h)
            have hmA : mate' x ∈ A0 := by
              rcases hA0_bdry x hxA (mate' x) (hH_to_L _ _ (hadj' x hne)) with h1 | h2
              · exact h1
              · exfalso
                rcases (by simpa [hD012] using h2 : mate' x = w₁ ∨ mate' x = w₂) with h | h
                · exact hmNPcyc (h ▸ hw1Pcyc)
                · have hfx := hDfix' w₂ hw2DJ
                  rw [← h, hinv' x] at hfx; exact hne hfx.symm
            exact ⟨Finset.mem_sdiff.mpr ⟨hmA, hmNPcyc⟩, hne⟩
          -- Fixed-point-free involution `mate'` on `Arem` gives `Even Arem.card`!
          let P : Finset (Sym2 J) := Arem.image (fun x => s(x, mate' x))
          have h2P : 2 * P.card = Arem.card := by
            rw [Finset.card_eq_sum_card_fiberwise (f := fun x => s(x, mate' x)) (s := Arem) (t := P)
              (fun x hx => Finset.mem_image_of_mem _ hx)]
            have h2 : ∀ e ∈ P, (Arem.filter (fun x => s(x, mate' x) = e)).card = 2 := by
              intro e he; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
              have hset : Arem.filter (fun x => s(x, mate' x) = s(a, mate' a)) = {a, mate' a} := by
                ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨_, heq⟩; exact Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left x (mate' x))
                · rintro (rfl | rfl)
                  · exact ⟨ha, rfl⟩
                  · exact ⟨(hArem_closed a ha).1, by rw [hinv' a, Sym2.eq_swap]⟩
              rw [hset, Finset.card_pair (hArem_closed a ha).2.symm]
            rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
          exact Nat.not_even_iff_odd.mpr hArem_odd ⟨P.card, by omega⟩
        -- Now case-split on `y ∈ Pcyc'` and `z ∈ Pcyc'`!
        change ExtOut'.card + ∑ w ∈ D0,
            (if w ∈ DJ then (if (∀ a ∈ A0, ¬ H.Adj w a) ∧ Pcyc' ⊆ A0 then 0 else 2) else if w ∈ Pcyc' then 0 else 1) ≥ 4 at hcap
        rw [hD0_yz, Finset.sum_pair hyz_ne] at hcap
        by_cases hyPcyc : y ∈ Pcyc' <;> by_cases hzPcyc : z ∈ Pcyc'
        · -- BOTH `y, z ∈ Pcyc'`: `cap y = 0, cap z = 0`, `ExtOut' ≤ 3` → `4 ≤ 3`!
          have hyND : y ∉ DJ := hPcyc'_ND y hyPcyc
          have hzND : z ∉ DJ := hPcyc'_ND z hzPcyc
          obtain ⟨ry, _, hry⟩ := Finset.mem_image.mp (hPcyc'eq ▸ hyPcyc)
          obtain ⟨rz, _, hrz⟩ := Finset.mem_image.mp (hPcyc'eq ▸ hzPcyc)
          have hryz_adj : rz = finSucc ry ∨ ry = finSucc rz := by
            by_contra hnotadj
            have hne : ry ≠ rz := fun h => hyz_ne (hry.symm.trans ((congrArg f' h).trans hrz))
            have hex_mid : ∃ rm : Fin 5, (rm = finSucc ry ∨ ry = finSucc rm) ∧ (rm = finSucc rz ∨ rz = finSucc rm) :=
              fin5_nonadj_common_nbr ry rz hne hnotadj
            obtain ⟨rm, hm1, hm2⟩ := hex_mid
            have ha1 : AreCompatible K (f' ry).1 (f' rm).1 := by
              rcases hm1 with rfl | rfl
              · exact (hdg'.2.2.2.2.2 Z.s Z.hsF _ _ (hf'arr ry)).1
              · exact compat_symm (hdg'.2.2.2.2.2 Z.s Z.hsF _ _ (hf'arr rm)).1
            have ha2 : AreCompatible K (f' rm).1 (f' rz).1 := by
              rcases hm2 with rfl | rfl
              · exact compat_symm (hdg'.2.2.2.2.2 Z.s Z.hsF _ _ (hf'arr rz)).1
              · exact (hdg'.2.2.2.2.2 Z.s Z.hsF _ _ (hf'arr rm)).1
            exact hTFJ (f' ry) (f' rm) (f' rz) ha1 ha2 (by rw [hry, hrz]; exact hCompat_yz)
          have hidx_le3 : (Finset.univ.filter (fun r : Fin 5 => f' r ∈ D0 ∨ f' (finSucc r) ∈ D0)).card ≤ 3 := by
            have heq_f : Finset.univ.filter (fun r : Fin 5 => f' r ∈ D0 ∨ f' (finSucc r) ∈ D0) =
                Finset.univ.filter (fun r : Fin 5 => r = ry ∨ r = rz ∨ finSucc r = ry ∨ finSucc r = rz) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hD0_yz, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ((h | h) | (h | h))
                · exact Or.inl (hf'inj (h.trans hry.symm))
                · exact Or.inr (Or.inl (hf'inj (h.trans hrz.symm)))
                · exact Or.inr (Or.inr (Or.inl (hf'inj (h.trans hry.symm))))
                · exact Or.inr (Or.inr (Or.inr (hf'inj (h.trans hrz.symm))))
              · rintro (rfl | rfl | h | h)
                · exact Or.inl (Or.inl hry)
                · exact Or.inl (Or.inr hrz)
                · exact Or.inr (Or.inl (h.symm ▸ hry))
                · exact Or.inr (Or.inr (h.symm ▸ hrz))
            rw [heq_f]
            rcases hryz_adj with h | h
            · subst h; fin_cases ry <;> decide
            · subst h; fin_cases rz <;> decide
          simp only [hyND, hzND, hyPcyc, hzPcyc, ↓reduceIte] at hcap
          omega
        · -- `y ∈ Pcyc'`, `z ∉ Pcyc'`: `ExtOut' ≤ 2`, `cap y = 0`, so `cap z ≥ 2` → `z ∈ DJ` → `h1_in_Pcyc_contra`!
          have hyND : y ∉ DJ := hPcyc'_ND y hyPcyc
          obtain ⟨ry, _, hry⟩ := Finset.mem_image.mp (hPcyc'eq ▸ hyPcyc)
          have hidx_le2 : (Finset.univ.filter (fun r : Fin 5 => f' r ∈ D0 ∨ f' (finSucc r) ∈ D0)).card ≤ 2 := by
            have heq_f : Finset.univ.filter (fun r : Fin 5 => f' r ∈ D0 ∨ f' (finSucc r) ∈ D0) =
                Finset.univ.filter (fun r : Fin 5 => r = ry ∨ finSucc r = ry) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hD0_yz, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ((h | h) | (h | h))
                · exact Or.inl (hf'inj (h.trans hry.symm))
                · exact False.elim (hzPcyc (hPcyc'eq ▸ h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
                · exact Or.inr (hf'inj (h.trans hry.symm))
                · exact False.elim (hzPcyc (hPcyc'eq ▸ h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
              · rintro (rfl | h)
                · exact Or.inl (Or.inl hry)
                · exact Or.inr (Or.inl (h.symm ▸ hry))
            rw [heq_f]; fin_cases ry <;> decide
          by_cases hzDJ : z ∈ DJ
          · exact h1_in_Pcyc_contra y z hD0_yz hyPcyc hzDJ
          · simp only [hyND, hzDJ, hyPcyc, hzPcyc, ↓reduceIte] at hcap; omega
        · -- `y ∉ Pcyc'`, `z ∈ Pcyc'`: symmetric!
          have hzND : z ∉ DJ := hPcyc'_ND z hzPcyc
          obtain ⟨rz, _, hrz⟩ := Finset.mem_image.mp (hPcyc'eq ▸ hzPcyc)
          have hidx_le2 : (Finset.univ.filter (fun r : Fin 5 => f' r ∈ D0 ∨ f' (finSucc r) ∈ D0)).card ≤ 2 := by
            have heq_f : Finset.univ.filter (fun r : Fin 5 => f' r ∈ D0 ∨ f' (finSucc r) ∈ D0) =
                Finset.univ.filter (fun r : Fin 5 => r = rz ∨ finSucc r = rz) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hD0_yz, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ((h | h) | (h | h))
                · exact False.elim (hyPcyc (hPcyc'eq ▸ h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
                · exact Or.inl (hf'inj (h.trans hrz.symm))
                · exact False.elim (hyPcyc (hPcyc'eq ▸ h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
                · exact Or.inr (hf'inj (h.trans hrz.symm))
              · rintro (rfl | h)
                · exact Or.inl (Or.inr hrz)
                · exact Or.inr (Or.inr (h.symm ▸ hrz))
            rw [heq_f]; fin_cases rz <;> decide
          by_cases hyDJ : y ∈ DJ
          · exact h1_in_Pcyc_contra z y (by rw [Finset.pair_comm]; exact hD0_yz) hzPcyc hyDJ
          · simp only [hyDJ, hzND, hyPcyc, hzPcyc, ↓reduceIte] at hcap; omega
        · -- NEITHER `y` nor `z` in `Pcyc'`: `ExtOut' = ∅`, and since `DJ ≠ D0`, at most one of `y, z` is in `DJ`, so `∑ cap ≤ 3 < 4`!
          have hidx0 : (Finset.univ.filter (fun r : Fin 5 => f' r ∈ D0 ∨ f' (finSucc r) ∈ D0)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro r _ h; rcases h with h1 | h2
            · rcases (by simpa [hD0_yz] using h1 : f' r = y ∨ f' r = z) with h | h
              · exact hyPcyc (hPcyc'eq ▸ h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
              · exact hzPcyc (hPcyc'eq ▸ h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
            · rcases (by simpa [hD0_yz] using h2 : f' (finSucc r) = y ∨ f' (finSucc r) = z) with h | h
              · exact hyPcyc (hPcyc'eq ▸ h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
              · exact hzPcyc (hPcyc'eq ▸ h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
          have hnotboth : ¬ (y ∈ DJ ∧ z ∈ DJ) := fun ⟨hyD, hzD⟩ => by
            have hsub : D0 ⊆ DJ := fun x hx => by
              rcases (by simpa [hD0_yz] using hx : x = y ∨ x = z) with rfl | rfl
              · exact hyD
              · exact hzD
            exact hDJ_eq_D0 (Finset.eq_of_subset_of_card_le hsub
              (by rw [hD0_yz, hDJ_eq', Finset.card_pair hyz_ne, Finset.card_pair hu'v'])).symm
          by_cases hyDJ : y ∈ DJ <;> by_cases hzDJ : z ∈ DJ
          · exact hnotboth ⟨hyDJ, hzDJ⟩
          · simp only [hyDJ, hzDJ, hyPcyc, hzPcyc, ↓reduceIte] at hcap; split_ifs at hcap <;> omega
          · simp only [hyDJ, hzDJ, hyPcyc, hzPcyc, ↓reduceIte] at hcap; split_ifs at hcap <;> omega
          · simp only [hyDJ, hzDJ, hyPcyc, hzPcyc, ↓reduceIte] at hcap; omega
  -- (5) `y` has an `H`-neighbor `u ∈ A0`!
  have hex_u_A0 : ∃ u ∈ A0, H.Adj y u := by
    by_contra hno_yA0; push_neg at hno_yA0
    -- Helper: at any `Z` with `DJ(Z) = D0`, if `Pcyc ⊆ A` (for `A ∈ {A0, N0}`) and some `w ∈ D0` has no `H`-neighbor in `A`, contradiction (`4 ≤ 2`)!
    have hno_single_bdry : ∀ (Z : ZeroOrigin K q J) (A : Finset J) (w : J),
        Finset.univ.filter (fun x : J => x.1 ∈ inactiveSet K {q} J Z.s) = D0 →
        ∀ (hAD_disj : Disjoint A D0), (∀ a ∈ A, ∀ b : J, L.Adj a b → b ∈ A ∨ b ∈ D0) →
        w ∈ D0 → (∀ a ∈ A, ¬ H.Adj w a) →
        (∃ (Pcyc : Finset J) (f : Fin 5 → J), Function.Injective f ∧
          ∃ (hPcyceq : Pcyc = Finset.univ.image f),
          (∀ r : Fin 5, shiftArrow K {q} J Z.F Z.s (f r).1 (f (finSucc r)).1) ∧
          ∃ (hPcycA : Pcyc ⊆ A),
          ∀ a ∈ A, ∀ haN : a ∉ D0, (L.induce {x : J | x ∉ D0}).connectedComponentMk ⟨a, haN⟩ =
            (L.induce {x : J | x ∉ D0}).connectedComponentMk ⟨f 0, fun h => Finset.disjoint_left.mp hAD_disj (hPcycA (hPcyceq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))) h⟩) →
        False := by
      intro Z A w hDJ_D0 hAD_disj hAbdry hwD0 hw_noA ⟨Pcyc, fP, hfPinj, hPcyceq, hfParr, hPcycA, hA_cc⟩
      obtain ⟨_, _, Pcyc', f', U_Pcyc', _, _, _, _, _, _, _, _, _, hf'inj, hPcyc'eq, hf'arr, hSt'_f, hPcyc'_ND, hPcyc'_cc, _, _, _, _, _, _, _, _, _, hBdryCap, _⟩ :=
        zero_origin_structure hd hK hJ hq hqJ hTFJ hEven hs Z
      have hdg' := lemma_midpoint_digraph hd hK hQ hJ hdisJ hTFJ Z.hF
      have hPcyc_eq_Pcyc' : Pcyc = Pcyc' := by
        have hym : y ∈ Finset.univ.filter (fun x : J => x.1 ∈ inactiveSet K {q} J Z.s) := hDJ_D0.symm ▸ hyD0
        have hDne' : (inactiveSet K {q} J Z.s).Nonempty := ⟨y.1, (Finset.mem_filter.mp hym).2⟩
        have h5_sel : ∀ r : Fin 5, (Z.s, (fP r).1, (fP (finSucc r)).1) ∈ (selectedArrows K q J Z.F ∅ ∅).filter (fun e => e.1 = Z.s) := by
          intro r
          have hpred := hfParr (finPred r); rw [finSucc_finPred_eq (by decide) r] at hpred
          have hsel : isSelectableArrow K {q} J Z.F Z.s (fP r).1 (fP (finSucc r)).1 :=
            ⟨Z.hsF, hfParr r, ⟨(fP (finPred r)).1, fun h => by have := hfPinj (Subtype.ext h); fin_cases r <;> simp [finPred, finSucc] at this, hpred⟩,
             ⟨(fP (finSucc (finSucc r))).1, fun h => by have := hfPinj (Subtype.ext h); fin_cases r <;> simp [finSucc] at this, hfParr (finSucc r)⟩⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Z.hsF, Finset.mem_product.mpr ⟨(fP r).2, (fP (finSucc r)).2⟩⟩,
            hsel, hDne', 5, fP, r, ⟨⟨2, rfl⟩, by decide, hfPinj, fun l => hdg'.2.2.2.2.2 Z.s Z.hsF _ _ (hfParr l)⟩,
            hfParr, rfl, rfl, ⟨Finset.notMem_empty _, Finset.notMem_empty _, fun h => Finset.notMem_empty _ h.1, fun h => Finset.notMem_empty _ h.1⟩⟩, rfl⟩
        exact Finset.eq_of_subset_of_card_le (fun x hx => by
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hPcyceq ▸ hx)
          obtain ⟨r', hr', _⟩ := hSt'_f _ (h5_sel r)
          exact hPcyc'eq ▸ (Subtype.ext hr' : fP r = f' r') ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
          (by rw [hPcyceq, hPcyc'eq, Finset.card_image_of_injective _ hfPinj, Finset.card_image_of_injective _ hf'inj])
      subst hPcyc_eq_Pcyc'
      have hcap := hBdryCap D0 A hAD_disj hAbdry (hDJ_D0.symm ▸ hAD_disj.symm)
        (fun a ha haN => by
          have haN0 : a ∉ D0 := hDJ_D0 ▸ haN
          have hf0Pcyc : fP 0 ∈ Pcyc := hPcyceq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have hf0N0 : fP 0 ∉ D0 := fun h => Finset.disjoint_left.mp hAD_disj (hPcycA hf0Pcyc) h
          have h1 := hA_cc a ha haN0
          have h2 := hPcyc'_cc (fP 0) hf0Pcyc (hDJ_D0.symm ▸ hf0N0)
          have hcast : ∀ (S₁ S₂ : Finset J) (hS : S₁ = S₂) (x1 x2 : J) (hx1 : x1 ∉ S₁) (hx2 : x2 ∉ S₁),
              (L.induce {x : J | x ∉ S₁}).connectedComponentMk ⟨x1, hx1⟩ = (L.induce {x : J | x ∉ S₁}).connectedComponentMk ⟨x2, hx2⟩ →
              (L.induce {x : J | x ∉ S₂}).connectedComponentMk ⟨x1, hS ▸ hx1⟩ =
              (L.induce {x : J | x ∉ S₂}).connectedComponentMk ⟨x2, hS ▸ hx2⟩ := by
            rintro S₁ _ rfl x1 x2 hx1 hx2 heq; exact heq
          exact (hcast D0 _ hDJ_D0.symm a (fP 0) haN0 hf0N0 h1).trans h2)
        (hPcycA.trans Finset.subset_union_left)
      -- `ExtOut = ∅` since `Pcyc ⊆ A` so every `extRole` is `H`-adjacent to `A`, hence in `A ∪ D0`!
      have hExtOut0 : ((selectedArrows K q J Z.F ∅ ∅).filter (fun e => e.1 = Z.s) |>.filter
          (fun e => ¬ isTwoVertexPath K {q} J Z.F (Z.ρ.termS e) e.2.2 e.2.1) |>.filter
          (fun e => (Z.ρ.extRole e).1 ∉ (A ∪ D0).image Subtype.val)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro e he heOut
        obtain ⟨heSt, henc⟩ := Finset.mem_filter.mp he; obtain ⟨heS, _⟩ := Finset.mem_filter.mp heSt
        obtain ⟨r, hr1, hr2⟩ := hSt'_f e heSt
        have hr1A : f' r ∈ A := hPcycA (hPcyc'eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hr2A : f' (finSucc r) ∈ A := hPcycA (hPcyc'eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hex := Z.ρ.ext_spec e heS henc; let wJ : J := ⟨(Z.ρ.extRole e).1, hex.1⟩
        cases hrb : (Z.ρ.extRole e).2
        · simp only [hrb, ↓reduceIte] at hex
          have hH : H.Adj (f' (finSucc r)) wJ := SimpleGraph.Adj.symm (G := H) ⟨hr2 ▸ hex.2.2.2.2.2.1, hr2 ▸ hex.2.2.2.2.2.2.1⟩
          rcases hAbdry _ hr2A wJ (hH_to_L _ _ hH) with h1 | h2
          · exact heOut (Finset.mem_image_of_mem Subtype.val (Finset.mem_union_left _ h1))
          · exact heOut (Finset.mem_image_of_mem Subtype.val (Finset.mem_union_right _ h2))
        · simp only [hrb, Bool.true_eq_false, ↓reduceIte] at hex
          have hH : H.Adj (f' r) wJ := ⟨hr1 ▸ hex.2.2.2.2.2.1, hr1 ▸ hex.2.2.2.2.2.2.1⟩
          rcases hAbdry _ hr1A wJ (hH_to_L _ _ hH) with h1 | h2
          · exact heOut (Finset.mem_image_of_mem Subtype.val (Finset.mem_union_left _ h1))
          · exact heOut (Finset.mem_image_of_mem Subtype.val (Finset.mem_union_right _ h2))
      rw [hExtOut0, zero_add] at hcap
      have hD0_w : ∃ w' : J, w ≠ w' ∧ D0 = {w, w'} := by
        rcases (by simpa [hD0_yz] using hwD0 : w = y ∨ w = z) with rfl | rfl
        · exact ⟨z, hyz_ne, hD0_yz⟩
        · exact ⟨y, hyz_ne.symm, by rw [Finset.pair_comm]; exact hD0_yz⟩
      obtain ⟨w', hww', hD0ww'⟩ := hD0_w
      rw [hD0ww', Finset.sum_pair hww', if_pos (hDJ_D0.symm ▸ hwD0), if_pos ⟨hw_noA, hPcycA⟩, zero_add] at hcap
      split_ifs at hcap <;> omega
    -- Pick any `a ∈ A0`, get a zero origin `Z'` whose pentagon `Pcyc'` contains `a` (hence meets `A0`)!
    obtain ⟨a0, ha0⟩ := hA0_ne
    have h3a0 : 3 ≤ (Finset.univ.filter (fun u : J => H.Adj a0 u)).card := hdeg3 a0
    have hposa0 : 0 < (Finset.univ.filter (fun u : J => H.Adj a0 u)).card := by omega
    obtain ⟨b0, hb0⟩ := Finset.card_pos.mp hposa0
    have ha0b0 : H.Adj a0 b0 := (Finset.mem_filter.mp hb0).2
    obtain ⟨Z', _, _, Pcyc', f', _, _, _, hPcyc'eq, hf'inj, hf'arr, _, _, _, ha0Pcyc', _, _⟩ :=
      hord_pentagon b0 a0 ha0b0.symm
    have hcl := hClaim Z' Pcyc' ⟨f', hf'inj, hPcyc'eq, hf'arr⟩ ⟨a0, Finset.mem_inter.mpr ⟨ha0Pcyc', ha0⟩⟩
    by_cases hDJ'_D0 : Finset.univ.filter (fun x : J => x.1 ∈ inactiveSet K {q} J Z'.s) = D0
    · -- `Pcyc'` avoids `D0` and meets `A0`, so `Pcyc' ⊆ A0`! Apply `hno_single_bdry` to `Z', A0, y`!
      have hdg' := lemma_midpoint_digraph hd hK hQ hJ hdisJ hTFJ Z'.hF
      have hPcyc'_ND0 : ∀ r : Fin 5, f' r ∉ D0 := fun r h => by
        have hmem : f' r ∈ Finset.univ.filter (fun x : J => x.1 ∈ inactiveSet K {q} J Z'.s) := hDJ'_D0.symm ▸ h
        exact (activeSet_mem_iff.mp (hf'arr r).2.1).2 (Finset.mem_filter.mp hmem).2
      have hPcyc'_sub_A0 : Pcyc' ⊆ A0 := by
        obtain ⟨r0, _, hr0⟩ := Finset.mem_image.mp (hPcyc'eq ▸ ha0Pcyc')
        have hr0A : f' r0 ∈ A0 := hr0.symm ▸ ha0
        have hstep : ∀ n : ℕ, f' ⟨(r0.1 + n) % 5, Nat.mod_lt _ (by decide)⟩ ∈ A0 := by
          intro n; induction n with
          | zero => simpa [Nat.mod_eq_of_lt r0.2] using hr0A
          | succ n ih =>
            have hs_eq : finSucc (⟨(r0.1 + n) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
                ⟨(r0.1 + (n + 1)) % 5, Nat.mod_lt _ (by decide)⟩ := by ext; simp [finSucc, Nat.add_assoc]
            have hadj := hH_to_L _ _ (hdg'.2.2.2.2.2 Z'.s Z'.hsF _ _ (hf'arr ⟨(r0.1 + n) % 5, Nat.mod_lt _ (by decide)⟩))
            rw [hs_eq] at hadj
            exact (hA0_bdry _ ih _ hadj).resolve_right (hPcyc'_ND0 _)
        intro x hx; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hPcyc'eq ▸ hx)
        have hmod : (r0.1 + (r.1 + 5 - r0.1)) % 5 = r.1 := by
          have h5 : r0.1 + (r.1 + 5 - r0.1) = 5 + r.1 := by omega
          rw [h5, Nat.add_mod_left, Nat.mod_eq_of_lt r.2]
        have hfi : (⟨(r0.1 + (r.1 + 5 - r0.1)) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = r := Fin.ext hmod
        exact hfi ▸ hstep (r.1 + 5 - r0.1)
      exact hno_single_bdry Z' A0 y hDJ'_D0 hA0_disj_D0 hA0_bdry hyD0 hno_yA0
        ⟨Pcyc', f', hf'inj, hPcyc'eq, hf'arr, hPcyc'_sub_A0, fun a ha haN => by
          have ha1 := (Finset.mem_filter.mp (hA0_def ▸ ha)).2.choose_spec
          have hf0in : f' 0 ∈ A0 := hPcyc'_sub_A0 (hPcyc'eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
          have hf01 := (Finset.mem_filter.mp (hA0_def ▸ hf0in)).2.choose_spec
          exact ha1.trans hf01.symm⟩
    · -- `DJ(Z') ≠ D0` → by Claim, `z` has NO `L`-neighbor (hence no `H`-neighbor!) in `N0`!
      have hz_noN0 : ∀ w ∈ N0, ¬ H.Adj z w := fun w hw h => hcl.2 hDJ'_D0 w hw (hH_to_L _ _ h)
      -- At `Z0`, `Pcyc0` lies in EITHER `A0` (contradicting `hno_yA0`) OR `N0` (contradicting `hz_noN0`)!
      rcases hcA0_cases with hU | hU
      · have hPcyc0_A0 : Pcyc0 ⊆ A0 := fun x hx => hA0_def ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPcyc0_ND x hx, (hPcyc0_cc x hx (hPcyc0_ND x hx)).trans hU.symm⟩
        exact hno_single_bdry Z0 A0 y rfl hA0_disj_D0 hA0_bdry hyD0 hno_yA0
          ⟨Pcyc0, f0, hf0inj, hPcyc0eq, hf0arr, hPcyc0_A0, fun a ha haN => by
            have ha1 := (Finset.mem_filter.mp (hA0_def ▸ ha)).2.choose_spec
            have hf0in : f0 0 ∈ A0 := hPcyc0_A0 (hPcyc0eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
            have hf01 := (Finset.mem_filter.mp (hA0_def ▸ hf0in)).2.choose_spec
            exact ha1.trans hf01.symm⟩
      · have hU_N0 : U_Pcyc0 = cN0 := by dsimp only [cN0]; rw [if_neg (hU ▸ hUP0_ne.symm)]
        have hPcyc0_N0 : Pcyc0 ⊆ N0 := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPcyc0_ND x hx, (hPcyc0_cc x hx (hPcyc0_ND x hx)).trans hU_N0⟩
        exact hno_single_bdry Z0 N0 z rfl hN0_disj_D0 hN0_bdry hzD0 hz_noN0
          ⟨Pcyc0, f0, hf0inj, hPcyc0eq, hf0arr, hPcyc0_N0, fun a ha haN => by
            have ha1 := (Finset.mem_filter.mp ha).2.choose_spec
            have hf0in : f0 0 ∈ N0 := hPcyc0_N0 (hPcyc0eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
            have hf01 := (Finset.mem_filter.mp hf0in).2.choose_spec
            exact ha1.trans hf01.symm⟩
  obtain ⟨u, huA0, hyu⟩ := hex_u_A0
  -- (6) `S_y` (neighbors of `y` on zero-origin pentagons through `y`) is disjoint from `A0`, has card 3,
  -- `N_H(y) ∩ A0 = {u}`, `N_H(y) \ A0 = S_y`, and all 3 elements of `S_y` lie in the same component of `L - {y}`!
  let Sy := Finset.univ.filter (fun w : J => H.Adj y w ∧
    ∃ (Z : ZeroOrigin K q J) (f : Fin 5 → J), Function.Injective f ∧
      (∀ r : Fin 5, shiftArrow K {q} J Z.F Z.s (f r).1 (f (finSucc r)).1) ∧
      (∃ r₁, f r₁ = y) ∧ (∃ r₂, f r₂ = w))
  have hSy_disj_A0 : Disjoint Sy A0 := Finset.disjoint_left.mpr fun w hwS hwA => by
    obtain ⟨_, _, Z, f, hfinj, hfarr, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩ := Finset.mem_filter.mp hwS
    have hcl := hClaim Z (Finset.univ.image f) ⟨f, hfinj, rfl, hfarr⟩
      ⟨w, Finset.mem_inter.mpr ⟨hr₂ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _), hwA⟩⟩
    exact (activeSet_mem_iff.mp (hr₁ ▸ (hfarr r₁).2.1)).2 (Finset.mem_filter.mp hcl.1).2
  have hSy_ge3 : 3 ≤ Sy.card := by
    -- Helper: for any `w` with `H.Adj y w`, `hord_pentagon w y` gives 2 distinct elements of `Sy.erase w`!
    have hex2 : ∀ w : J, H.Adj y w → ∃ w₁ ∈ Sy, ∃ w₂ ∈ Sy, w₁ ≠ w₂ ∧ w₁ ≠ w ∧ w₂ ≠ w := by
      intro w hyw
      obtain ⟨Z, _, _, Pcyc, f, _, _, _, hPcyceq, hfinj, hfarr, _, _, _, hyPcyc, hwNPcyc, _⟩ := hord_pentagon w y hyw.symm
      obtain ⟨ry, _, hry⟩ := Finset.mem_image.mp (hPcyceq ▸ hyPcyc)
      have hdg' := lemma_midpoint_digraph hd hK hQ hJ hdisJ hTFJ Z.hF
      let w₁ := f (finSucc ry); let w₂ := f (finPred ry)
      have hw1_adj : H.Adj y w₁ := hry ▸ hdg'.2.2.2.2.2 Z.s Z.hsF _ _ (hfarr ry)
      have hw2_adj : H.Adj y w₂ := by
        have h := hfarr (finPred ry); rw [finSucc_finPred_eq (by decide) ry, hry] at h
        exact SimpleGraph.Adj.symm (G := H) (hdg'.2.2.2.2.2 Z.s Z.hsF _ _ h)
      have hw1_Sy : w₁ ∈ Sy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1_adj, Z, f, hfinj, hfarr, ⟨ry, hry⟩, ⟨finSucc ry, rfl⟩⟩
      have hw2_Sy : w₂ ∈ Sy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2_adj, Z, f, hfinj, hfarr, ⟨ry, hry⟩, ⟨finPred ry, rfl⟩⟩
      have hne12 : w₁ ≠ w₂ := fun h => by have := hfinj h; fin_cases ry <;> simp [finSucc, finPred] at this
      have hne1w : w₁ ≠ w := fun h => hwNPcyc (hPcyceq ▸ h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hne2w : w₂ ≠ w := fun h => hwNPcyc (hPcyceq ▸ h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      exact ⟨w₁, hw1_Sy, w₂, hw2_Sy, hne12, hne1w, hne2w⟩
    obtain ⟨w₁, hw1S, w₂, hw2S, h12, _, _⟩ := hex2 u hyu
    obtain ⟨w₃, hw3S, w₄, hw4S, h34, h31, h41⟩ := hex2 w₁ (Finset.mem_filter.mp hw1S).2.1
    by_cases h32 : w₃ = w₂
    · have h42 : w₄ ≠ w₂ := fun h => h34 (h32.trans h.symm)
      have hsub : ({w₁, w₂, w₄} : Finset J) ⊆ Sy :=
        Finset.insert_subset_iff.mpr ⟨hw1S, Finset.insert_subset_iff.mpr ⟨hw2S, Finset.singleton_subset_iff.mpr hw4S⟩⟩
      have hc : ({w₁, w₂, w₄} : Finset J).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h41.symm]), Finset.card_pair h42.symm]
      exact hc ▸ Finset.card_le_card hsub
    · have hsub : ({w₁, w₂, w₃} : Finset J) ⊆ Sy :=
        Finset.insert_subset_iff.mpr ⟨hw1S, Finset.insert_subset_iff.mpr ⟨hw2S, Finset.singleton_subset_iff.mpr hw3S⟩⟩
      have hc : ({w₁, w₂, w₃} : Finset J).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h31.symm]), Finset.card_pair (Ne.symm h32)]
      exact hc ▸ Finset.card_le_card hsub
  have hNy_eq : Finset.univ.filter (fun w : J => H.Adj y w) = insert u Sy := by
    have huNSy : u ∉ Sy := fun h => Finset.disjoint_left.mp hSy_disj_A0 h huA0
    have hsub : insert u Sy ⊆ Finset.univ.filter (fun w : J => H.Adj y w) :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyu⟩,
        fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_insert_of_notMem huNSy]
      have h4 : (Finset.univ.filter (fun w : J => H.Adj y w)).card ≤ 4 := hdeg4 y
      omega)).symm
  have hSy_card3 : Sy.card = 3 := by
    have huNSy : u ∉ Sy := fun h => Finset.disjoint_left.mp hSy_disj_A0 h huA0
    have h1 := congrArg Finset.card hNy_eq; rw [Finset.card_insert_of_notMem huNSy] at h1
    have h4 : (Finset.univ.filter (fun w : J => H.Adj y w)).card ≤ 4 := hdeg4 y
    omega
  -- All 3 elements of `Sy` are mutually reachable in `L - {y}`!
  let Ly := L.induce {w : J | w ≠ y}
  have hSy_conn : ∀ w₁ ∈ Sy, ∀ w₂ ∈ Sy, ∀ (h1 : w₁ ≠ y) (h2 : w₂ ≠ y), Ly.Reachable ⟨w₁, h1⟩ ⟨w₂, h2⟩ := by
    -- Every `w ∈ Sy` is `Ly`-reachable from some `w' ∈ Sy \ {w}` (its partner on the same pentagon `Pcyc'` through `y`)!
    have hpartner : ∀ w ∈ Sy, ∃ w' ∈ Sy, w' ≠ w ∧ ∀ (h1 : w ≠ y) (h2 : w' ≠ y), Ly.Reachable ⟨w, h1⟩ ⟨w', h2⟩ := by
      intro w hw
      obtain ⟨_, _, Z, f, hfinj, hfarr, ⟨ry, hry⟩, ⟨rw', hrw⟩⟩ := Finset.mem_filter.mp hw
      have hdg' := lemma_midpoint_digraph hd hK hQ hJ hdisJ hTFJ Z.hF
      have hadj_f : ∀ r : Fin 5, L.Adj (f r) (f (finSucc r)) := fun r =>
        hH_to_L _ _ (hdg'.2.2.2.2.2 Z.s Z.hsF _ _ (hfarr r))
      -- The two neighbors of `y` on `f` are `f (finSucc ry)` and `f (finPred ry)`, connected in `L - {y}` by the 3-edge path!
      let a1 := f (finSucc ry); let a2 := f (finSucc (finSucc ry)); let a3 := f (finPred (finPred ry)); let a4 := f (finPred ry)
      have ha_ne : ∀ r : Fin 5, r ≠ ry → f r ≠ y := fun r hr h => hr (hfinj (h.trans hry.symm))
      have hr1 : a1 ≠ y := ha_ne _ (by fin_cases ry <;> decide)
      have hr2 : a2 ≠ y := ha_ne _ (by fin_cases ry <;> decide)
      have hr3 : a3 ≠ y := ha_ne _ (by fin_cases ry <;> decide)
      have hr4 : a4 ≠ y := ha_ne _ (by fin_cases ry <;> decide)
      have hpath14 : Ly.Reachable ⟨a1, hr1⟩ ⟨a4, hr4⟩ := by
        have e1 : Ly.Adj ⟨a1, hr1⟩ ⟨a2, hr2⟩ := hadj_f (finSucc ry)
        have e2 : Ly.Adj ⟨a2, hr2⟩ ⟨a3, hr3⟩ := by
          have h := hadj_f (finSucc (finSucc ry))
          have heq : finSucc (finSucc (finSucc ry)) = finPred (finPred ry) := by fin_cases ry <;> decide
          rwa [heq] at h
        have e3 : Ly.Adj ⟨a3, hr3⟩ ⟨a4, hr4⟩ := by
          have h := hadj_f (finPred (finPred ry))
          have heq : finSucc (finPred (finPred ry)) = finPred ry := finSucc_finPred_eq (by decide) (finPred ry)
          rwa [heq] at h
        exact e1.reachable.trans (e2.reachable.trans e3.reachable)
      have hw_ne_y : w ≠ y := (H.ne_of_adj (Finset.mem_filter.mp hw).2.1).symm
      -- `w` is `H`-adjacent to `y` and on `f`, so `rw'` MUST be `finSucc ry` or `finPred ry` (else triangle!)
      have hrw_cases : rw' = finSucc ry ∨ rw' = finPred ry := by
        by_contra hnotadj
        have hne_y : rw' ≠ ry := fun h => hw_ne_y (hrw.symm.trans ((congrArg f h).trans hry))
        have hcases : rw' = finSucc (finSucc ry) ∨ rw' = finPred (finPred ry) :=
          fin5_other_two_sym ry rw' hne_y hnotadj
        rcases hcases with rfl | rfl
        · exact hTFJ y a1 w (hry ▸ (hdg'.2.2.2.2.2 Z.s Z.hsF _ _ (hfarr ry)).1)
            (hrw ▸ (hdg'.2.2.2.2.2 Z.s Z.hsF _ _ (hfarr (finSucc ry))).1) (Finset.mem_filter.mp hw).2.1.1
        · have h1 := hfarr (finPred ry); rw [finSucc_finPred_eq (by decide) ry, hry] at h1
          have h2 := hfarr (finPred (finPred ry)); rw [finSucc_finPred_eq (by decide) (finPred ry)] at h2
          exact hTFJ y a4 w (compat_symm (hdg'.2.2.2.2.2 Z.s Z.hsF _ _ h1).1)
            (hrw ▸ compat_symm (hdg'.2.2.2.2.2 Z.s Z.hsF _ _ h2).1) (Finset.mem_filter.mp hw).2.1.1
      have ha1_Sy : a1 ∈ Sy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hry ▸ hdg'.2.2.2.2.2 Z.s Z.hsF _ _ (hfarr ry),
        Z, f, hfinj, hfarr, ⟨ry, hry⟩, ⟨finSucc ry, rfl⟩⟩
      have ha4_Sy : a4 ∈ Sy := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := hfarr (finPred ry); rw [finSucc_finPred_eq (by decide) ry, hry] at h
        exact SimpleGraph.Adj.symm (G := H) (hdg'.2.2.2.2.2 Z.s Z.hsF _ _ h),
        Z, f, hfinj, hfarr, ⟨ry, hry⟩, ⟨finPred ry, rfl⟩⟩
      have h14_ne : a1 ≠ a4 := fun h => by have := hfinj h; fin_cases ry <;> simp [finSucc, finPred] at this
      rcases hrw_cases with rfl | rfl
      · exact ⟨a4, ha4_Sy, fun h => h14_ne (h.trans hrw.symm).symm, fun h1 h2 => by
          have : (⟨w, h1⟩ : {x : J // x ≠ y}) = ⟨a1, hr1⟩ := Subtype.ext hrw.symm; rw [this]; exact hpath14⟩
      · exact ⟨a1, ha1_Sy, fun h => h14_ne (h.trans hrw.symm), fun h1 h2 => by
          have : (⟨w, h1⟩ : {x : J // x ≠ y}) = ⟨a4, hr4⟩ := Subtype.ext hrw.symm; rw [this]; exact hpath14.symm⟩
    -- On a 3-element set `Sy`, if every element has a distinct reachable partner, all elements are mutually reachable!
    intro w₁ hw1 w₂ hw2 h1 h2
    by_cases heq : w₁ = w₂
    · subst heq; exact SimpleGraph.Reachable.refl _
    · obtain ⟨p1, hp1S, hp1ne, hr1⟩ := hpartner w₁ hw1
      by_cases h12 : p1 = w₂
      · subst h12; exact hr1 h1 h2
      · obtain ⟨p2, hp2S, hp2ne, hr2⟩ := hpartner w₂ hw2
        have hp2_cases : p2 = w₁ ∨ p2 = p1 := by
          have hsub : ({w₁, w₂, p1} : Finset J) = Sy := Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hw1, Finset.insert_subset_iff.mpr ⟨hw2, Finset.singleton_subset_iff.mpr hp1S⟩⟩)
            (by rw [Finset.card_insert_of_notMem (by simp [heq, hp1ne.symm]), Finset.card_pair (Ne.symm h12), hSy_card3])
          have : p2 ∈ ({w₁, w₂, p1} : Finset J) := hsub.symm ▸ hp2S
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact False.elim (hp2ne rfl)
          · exact Or.inr rfl
        rcases hp2_cases with rfl | rfl
        · exact (hr2 h2 h1).symm
        · exact (hr1 h1 (H.ne_of_adj (Finset.mem_filter.mp hp1S).2.1).symm).trans (hr2 h2 _).symm
  -- (7) Apply `hord_pentagon` to `y, u` → `ZeroOrigin Z''` with pentagon `Pcyc''` through `u`, transferring on arrow entering `u`,
  -- and apply `zero_origin_structure (b)` at `Z'', y` for the FINAL CONTRADICTION!
  obtain ⟨Z'', u'', v'', Pcyc'', f'', e_u, _, hDJ''_eq, hPcyc''eq, hf''inj, hf''arr, heuC, heus, heu_u, huPcyc'', _, hin''⟩ :=
    hord_pentagon y u hyu
  obtain ⟨_, _, Pcyc''2, f''2, U_Pcyc'', _, _, _, _, _, _, _, _, _, hf''2inj, hPcyc''2eq, hf''2arr, hSt''_f, hPcyc''2_ND, hPcyc''2_cc, _, _, _, _, _, _, _, _, _, _, hSlackContra⟩ :=
    zero_origin_structure hd hK hJ hq hqJ hTFJ hEven hs Z''
  have hcl'' := hClaim Z'' Pcyc'' ⟨f'', hf''inj, hPcyc''eq, hf''arr⟩ ⟨u, Finset.mem_inter.mpr ⟨huPcyc'', huA0⟩⟩
  have hyDJ'' : y ∈ Finset.univ.filter (fun x : J => x.1 ∈ inactiveSet K {q} J Z''.s) := hcl''.1
  -- Show `Pcyc'' = Pcyc''2`
  have hdg'' := lemma_midpoint_digraph hd hK hQ hJ hdisJ hTFJ Z''.hF
  have hPcyc''_eq : Pcyc'' = Pcyc''2 := by
    have hDne'' : (inactiveSet K {q} J Z''.s).Nonempty := ⟨y.1, (Finset.mem_filter.mp hyDJ'').2⟩
    have h5_sel : ∀ r : Fin 5, (Z''.s, (f'' r).1, (f'' (finSucc r)).1) ∈ (selectedArrows K q J Z''.F ∅ ∅).filter (fun e => e.1 = Z''.s) := by
      intro r
      have hpred := hf''arr (finPred r); rw [finSucc_finPred_eq (by decide) r] at hpred
      have hsel : isSelectableArrow K {q} J Z''.F Z''.s (f'' r).1 (f'' (finSucc r)).1 :=
        ⟨Z''.hsF, hf''arr r, ⟨(f'' (finPred r)).1, fun h => by have := hf''inj (Subtype.ext h); fin_cases r <;> simp [finPred, finSucc] at this, hpred⟩,
         ⟨(f'' (finSucc (finSucc r))).1, fun h => by have := hf''inj (Subtype.ext h); fin_cases r <;> simp [finSucc] at this, hf''arr (finSucc r)⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Z''.hsF, Finset.mem_product.mpr ⟨(f'' r).2, (f'' (finSucc r)).2⟩⟩,
        hsel, hDne'', 5, f'', r, ⟨⟨2, rfl⟩, by decide, hf''inj, fun l => hdg''.2.2.2.2.2 Z''.s Z''.hsF _ _ (hf''arr l)⟩,
        hf''arr, rfl, rfl, ⟨Finset.notMem_empty _, Finset.notMem_empty _, fun h => Finset.notMem_empty _ h.1, fun h => Finset.notMem_empty _ h.1⟩⟩, rfl⟩
    exact Finset.eq_of_subset_of_card_le (fun x hx => by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (hPcyc''eq ▸ hx)
      obtain ⟨r', hr', _⟩ := hSt''_f _ (h5_sel r)
      exact hPcyc''2eq ▸ (Subtype.ext hr' : f'' r = f''2 r') ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (by rw [hPcyc''eq, hPcyc''2eq, Finset.card_image_of_injective _ hf''inj, Finset.card_image_of_injective _ hf''2inj])
  subst hPcyc''_eq
  -- Key separation: EVERY `w ∈ Sy` lies OUTSIDE `U_Pcyc''` (in `L - DJ''`)!
  let DJ'' := Finset.univ.filter (fun x : J => x.1 ∈ inactiveSet K {q} J Z''.s)
  let Grem'' := L.induce {w : J | w ∉ DJ''}
  have hSy_out_UPcyc'' : ∀ w ∈ Sy, ∀ hwN : w ∉ DJ'', Grem''.connectedComponentMk ⟨w, hwN⟩ ≠ U_Pcyc'' := by
    intro w hwSy hwN hcc
    have huN : u ∉ DJ'' := hPcyc''2_ND u huPcyc''
    have hcc_wu : Grem''.connectedComponentMk ⟨w, hwN⟩ = Grem''.connectedComponentMk ⟨u, huN⟩ :=
      hcc.trans (hPcyc''2_cc u huPcyc'' huN).symm
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hcc_wu
    -- Lift walk `p` in `Grem''` to `L - D0` (if `DJ'' = D0`) or `L - {y}` (if `DJ'' ≠ D0`)!
    by_cases hDD : DJ'' = D0
    · -- `w` and `u ∈ A0` are in the same component of `L - D0`, so `w ∈ A0`, contradicting `Disjoint Sy A0`!
      have hwalk : ∀ (a b : {x : J // x ∉ DJ''}), Grem''.Walk a b → b.1 ∈ A0 → a.1 ∈ A0 := by
        intro a b p; induction p with
        | nil => exact id
        | @cons x1 x2 x3 hadj rest ih =>
          intro h3; exact (hA0_bdry x2.1 (ih h3) x1.1 hadj.symm).resolve_right (hDD ▸ x1.2)
      exact Finset.disjoint_left.mp hSy_disj_A0 hwSy (hwalk _ _ p huA0)
    · -- `DJ'' ≠ D0`: `z` has NO `L`-neighbor in `N0` (`hcl''.2 hDD`), so `N0` has NO `L`-neighbors outside `N0 ∪ {y}`!
      have hN0_bdry_y : ∀ a ∈ N0, ∀ b : J, L.Adj a b → b ∈ N0 ∨ b = y := by
        intro a ha b hab
        rcases hN0_bdry a ha b hab with h1 | h2
        · exact Or.inl h1
        · rcases (by simpa [hD0_yz] using h2 : b = y ∨ b = z) with rfl | rfl
          · exact Or.inr rfl
          · exact False.elim (hcl''.2 hDD a ha hab.symm)
      -- Since `wN0 ∈ N0` and `H.Adj y wN0`, `wN0 ∈ Sy` (since `wN0 ∉ A0` so `wN0 ≠ u`!), hence `Sy ⊆ N0`!
      have hwN0_Sy : wN0 ∈ Sy := by
        have h1 : wN0 ∈ insert u Sy := hNy_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hywN0⟩
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact False.elim (Finset.disjoint_left.mp hA0_disj_N0 huA0 hwN0)
        · exact h2
      have hw_N0 : w ∈ N0 := by
        obtain ⟨q_walk⟩ := hSy_conn w hwSy wN0 hwN0_Sy (H.ne_of_adj (Finset.mem_filter.mp hwSy).2.1).symm (H.ne_of_adj hywN0).symm
        have hback : ∀ (a b : {x : J // x ≠ y}), Ly.Walk a b → b.1 ∈ N0 → a.1 ∈ N0 := by
          intro a b q_w; induction q_w with
          | nil => exact id
          | @cons x1 x2 x3 hadj rest ih =>
            intro h3; exact (hN0_bdry_y x2.1 (ih h3) x1.1 hadj.symm).resolve_right x1.2
        exact hback _ _ q_walk hwN0
      -- Now walk `p` in `Grem''` avoids `y ∈ DJ''`, starting at `w ∈ N0`, so ends at `u ∈ N0`, contradicting `Disjoint A0 N0`!
      have hfwd : ∀ (a b : {x : J // x ∉ DJ''}), Grem''.Walk a b → a.1 ∈ N0 → b.1 ∈ N0 := by
        intro a b p; induction p with
        | nil => exact id
        | @cons x1 x2 x3 hadj rest ih =>
          intro h1
          have h2 : x2.1 ∈ N0 := (hN0_bdry_y x1.1 h1 x2.1 hadj).resolve_right (fun h => x2.2 (h ▸ hyDJ''))
          exact ih h2
      exact Finset.disjoint_left.mp hA0_disj_N0 huA0 (hfwd _ _ p hw_N0)
  -- Apply `hSlackContra y hyDJ''`!
  apply hSlackContra y hyDJ''
  · -- (1) `∀ e ∈ StExt'', Z''.ρ.extRole e ≠ (y.1, false)`!
    intro e heExt heq
    obtain ⟨heSt, henc⟩ := Finset.mem_filter.mp heExt
    obtain ⟨heS, het⟩ := Finset.mem_filter.mp heSt
    obtain ⟨r, hr1, hr2⟩ := hSt''_f e heSt
    have hex := Z''.ρ.ext_spec e heS henc
    have hrb : (Z''.ρ.extRole e).2 = false := congrArg Prod.snd heq
    have hfst : (Z''.ρ.extRole e).1 = y.1 := congrArg Prod.fst heq
    simp only [hrb, ↓reduceIte] at hex
    have hy_adj : H.Adj y (f''2 (finSucc r)) :=
      ⟨by rw [← hfst, ← hr2]; exact hex.2.2.2.2.2.1,
       by rw [← hfst, ← hr2]; exact hex.2.2.2.2.2.2.1⟩
    have hf2_mem : f''2 (finSucc r) ∈ insert u Sy := hNy_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_adj⟩
    rcases Finset.mem_insert.mp hf2_mem with hfu | hfSy
    · -- `e.2.2 = u.1` → `e = e_u` (unique incoming arrow to `u` at `Z''.s`), contradicting `e ∈ StExt''` vs `e_u ∈ chargingArrows`!
      have heu_arr := (selected_selectable e_u (Finset.mem_filter.mp heuC).1).2.1
      have he_arr := (selected_selectable e heS).2.1
      have h22 : e.2.2 = u.1 := hr2.trans (congrArg Subtype.val hfu)
      have h21 : e.2.1 = e_u.2.1 := hdg''.2.2.2.1 Z''.s Z''.hsF u.1 _ _ (het ▸ h22 ▸ he_arr) (heus ▸ heu_u ▸ heu_arr)
      have he_eq : e = e_u := Prod.ext (het.trans heus.symm) (Prod.ext h21 (h22.trans heu_u.symm))
      exact henc (he_eq ▸ (Finset.mem_filter.mp heuC).2)
    · -- `f''2 (finSucc r) ∈ Sy ∩ Pcyc''` → contradicts `hSy_out_UPcyc''`!
      have hPcycm : f''2 (finSucc r) ∈ Pcyc'' := hPcyc''2eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact hSy_out_UPcyc'' _ hfSy (hPcyc''2_ND _ hPcycm) (hPcyc''2_cc _ hPcycm _)
  · -- (2) Every incoming `e' ∈ Arr(Z'')` suppressing `(y.1, false)` has `e'.2.1 ∉ DJ''` and `cc(e'.2.1) ≠ U_Pcyc''`!
    intro e' he'C he't hyne harr'
    have he'S := (Finset.mem_filter.mp he'C).1
    have hsel' := selected_selectable e' he'S
    have h2vt' : isTwoVertexPath K {q} J Z''.F Z''.s e'.2.2 e'.2.1 := he't ▸ (Finset.mem_filter.mp he'C).2
    have haW : e'.2.1 ∈ activeSet K {q} J Z''.s := h2vt'.1.1
    have haJ : e'.2.1 ∈ J := (activeSet_mem_iff.mp haW).1
    have haN : (⟨e'.2.1, haJ⟩ : J) ∉ DJ'' := fun h => (activeSet_mem_iff.mp haW).2 (Finset.mem_filter.mp h).2
    -- `e'.1` is a zero origin (by `hin''`!) whose pentagon contains BOTH `y` and `⟨e'.2.1, haJ⟩`, so `⟨e'.2.1, haJ⟩ ∈ Sy`!
    have hg_e' : gain Z''.ρ e'.1 = 0 := hin'' e' he'C he't
    have hsent_e' : 1 ≤ sent Z''.ρ e'.1 := Finset.one_le_card.mpr ⟨e', Finset.mem_filter.mpr ⟨he'C, rfl⟩⟩
    let Ze' : ZeroOrigin K q J := ⟨Z''.F, Z''.hF, Z''.ρ, e'.1, hsel'.1, hg_e', hsent_e'⟩
    obtain ⟨_, _, Pcyce', fe', _, _, _, _, _, _, _, _, _, _, hfe'inj, hPcyce'eq, hfe'arr, hSte'_f, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      zero_origin_structure hd hK hJ hq hqJ hTFJ hEven hs Ze'
    have he'St : e' ∈ (selectedArrows K q J Z''.F ∅ ∅).filter (fun e => e.1 = e'.1) :=
      Finset.mem_filter.mpr ⟨he'S, rfl⟩
    obtain ⟨r₀', he'1, _⟩ := hSte'_f e' he'St
    have hpred' := hfe'arr (finPred r₀'); rw [finSucc_finPred_eq (by decide) r₀', ← he'1] at hpred'
    have hy_eq : fe' (finPred r₀') = y := Subtype.ext (hdg''.2.2.2.1 e'.1 hsel'.1 e'.2.1 _ _ hpred' harr')
    have ha_eq : fe' r₀' = ⟨e'.2.1, haJ⟩ := Subtype.ext he'1.symm
    have hy_adj_a : H.Adj y ⟨e'.2.1, haJ⟩ := hdg''.2.2.2.2.2 e'.1 hsel'.1 y.1 e'.2.1 harr'
    have ha_Sy : (⟨e'.2.1, haJ⟩ : J) ∈ Sy :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_adj_a, Ze', fe', hfe'inj, hfe'arr, ⟨finPred r₀', hy_eq⟩, ⟨r₀', ha_eq⟩⟩
    exact ⟨haJ, haN, hSy_out_UPcyc'' ⟨e'.2.1, haJ⟩ ha_Sy haN⟩

end ComponentStrictHelpers

private theorem component_patch_accounting (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hCase2 : IsCase2Component K C q J)
    {useLJ : Bool} {B X : Finset J}
    (hSparse : IsSparseBarrier K q J useLJ B X)
    (hCap : useLJ = true ∨ (B ∪ X).Nonempty)
    (hConv : InConvexPosition (insert q C))
    (hCompat : ∃ i ∈ insert q C, ∃ j ∈ insert q C, AreCompatible K i j)
    (hND : NonDomination K (insert q C) C)
    (hJC : J ⊆ C)
    (hPM : HasPerfectMatching (unblockedGraph K {q} J))
    (hEven : Even J.card) :
    PatchAccounting K C q J B X := by
  classical
  obtain ⟨hC, hq, hqC, hTF, _, _, _, hcomp⟩ := hCase2
  have hQ : (({q} : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆ frontier K := by simpa using hq
  have hdisC : Disjoint ({q} : Finset (Fin d → ℝ)) C := by simp [hqC]
  have hND' := nd_union_singleton hND
  let H := unblockedGraph K {q} J
  let degH : J → ℕ := fun v => (Finset.univ.filter (fun u : J => H.Adj v u)).card
  -- Every vertex of `J` has an `H`-neighbor (from `hPM : HasPerfectMatching H`)!
  have hnoniso : ∀ j : J, ∃ i : J, H.Adj i j := by
    intro j; obtain ⟨M, hM, hsat⟩ := hPM
    obtain ⟨e, heM, hje⟩ := hsat j
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := hM.1 s(a, b) heM
      rcases Sym2.mem_iff.mp hje with rfl | rfl
      · exact ⟨b, hab.symm⟩
      · exact ⟨a, hab⟩
  -- Case A: `∃ j : J, degH j ≤ 2 ∨ j ∈ X`!
  by_cases hCaseA : ∃ j : J, degH j ≤ 2 ∨ j ∈ X
  · obtain ⟨j, hjA⟩ := hCaseA
    obtain ⟨i, hij⟩ := hnoniso j
    obtain ⟨Ω, hP, _⟩ := lemma_exclusive_patch hd hK hQ hC hdisC hTF hND' (hJC i.2) (hJC j.2) hij.1 hij.2 1 one_pos
    refine patch_accounting_of_pointwise Ω hP.1 hP.2.1 hP.2.2.1 fun F hF ρ t htF htΩ => ?_
    by_cases hiW : i.1 ∈ activeSet K {q} J t
    · by_cases hjW : j.1 ∈ activeSet K {q} J t
      · right
        have hjUnch : ¬ ∃ e ∈ chargingArrows ρ, ρ.termS e = t ∧ e.2.2 = j.1 := by
          rintro ⟨e, heC, het, hej⟩
          rcases hjA with hdeg2 | hjX
          · have hroles := patch_exclusions_roles hd hK hC hq hqC hTF hJC hF i.2 j.2 hij hP ρ htF htΩ hiW hjW
            obtain ⟨hai, z, hzi, hza, hjz, _⟩ := hroles.2.2.2.2.2 e heC het hej
            have hdg := lemma_midpoint_digraph hd hK hQ (fun _ hx => hC (hJC hx))
              (Finset.disjoint_singleton_left.mpr fun h => hqC (hJC h)) (triangle_free_subset hJC hTF) hF
            have h2vt : isTwoVertexPath K {q} J F t j.1 e.2.1 := het ▸ hej ▸ (Finset.mem_filter.mp heC).2
            let a : J := ⟨e.2.1, (activeSet_mem_iff.mp h2vt.1.1).1⟩
            have hja : H.Adj j a := hdg.2.2.2.2.2 t htF j.1 a.1 h2vt.1
            have hsub : ({i, a, z} : Finset J) ⊆ Finset.univ.filter (fun u : J => H.Adj j u) := fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases hx with rfl | rfl | rfl
              · exact hij.symm
              · exact hja
              · exact hjz
            have hne1 : i ≠ a := fun h => hai (congrArg Subtype.val h.symm)
            have hne2 : i ≠ z := fun h => hzi (congrArg Subtype.val h.symm)
            have hne3 : a ≠ z := fun h => hza (congrArg Subtype.val h.symm)
            have h3 : 3 ≤ degH j := by
              rw [show (3 : ℕ) = ({i, a, z} : Finset J).card by
                rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]]
              exact Finset.card_le_card hsub
            omega
          · obtain ⟨_, _, _, _, f, r₀, _, _, _, he2, hkept⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp heC).1
            exact hkept.2.1 ((Subtype.ext (he2.symm.trans hej) : f (finSucc r₀) = j) ▸ hjX)
        exact two_uncharged_start_exclusion hd hK hC hq hqC hTF hJC hEven hF hSparse
          i.2 j.2 hij hP ρ htF htΩ hiW hjW hjUnch
      · exact Or.inl ⟨j.1, j.2, (patch_inactive_exclusive hJC i.2 j.2 hP htF htΩ).2 hjW⟩
    · exact Or.inl ⟨i.1, i.2, (patch_inactive_exclusive hJC i.2 j.2 hP htF htΩ).1 hiW⟩
  · -- Not Case A: every `j : J` has `3 ≤ degH j` and `j ∉ X`!
    push_neg at hCaseA
    have hdeg3 : ∀ v : J, 3 ≤ degH v := fun v => (hCaseA v).1
    have hX_emp : X = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => (hCaseA v).2 hv
    by_cases hB_ne : B.Nonempty
    · -- Case B!
      obtain ⟨i, hiB⟩ := hB_ne
      by_contra hnot
      exact caseB_contradiction hd hK hC hq hqC hTF hJC hEven hND hSparse hdeg3 hiB hnot
    · -- Case C: `B = ∅`, `X = ∅`, hence `useLJ = true`!
      have hB_emp : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB_ne
      have huseT : useLJ = true := hCap.resolve_right (by simp [hB_emp, hX_emp])
      subst huseT hB_emp hX_emp
      -- Extract `J.Nonempty` and `H`-connectivity of `J` from `hcomp`!
      obtain ⟨cR, hcR⟩ := hcomp
      obtain ⟨r0, hr0⟩ := cR.nonempty_supp
      have hJne : J.Nonempty := ⟨r0.1, (hcR r0.1).mpr ⟨r0.2, hr0⟩⟩
      have hConn : ∀ u v : J, H.Reachable u v := by
        intro u v
        obtain ⟨huR, huC⟩ := (hcR u.1).mp u.2
        obtain ⟨hvR, hvC⟩ := (hcR v.1).mp v.2
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (huC.trans hvC.symm)
        have hlift : ∀ (a b : geRemainderFinset K C), (unblockedGraph K {q} (geRemainderFinset K C)).Walk a b →
            a ∈ cR.supp → ∀ (ha : a.1 ∈ J) (hb : b.1 ∈ J), H.Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
          intro a b p; induction p with
          | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
          | @cons x y' z hadj rest ih =>
            intro hxC hxJ hzJ
            have hyC : y' ∈ cR.supp := (cc_adj hadj).symm.trans hxC
            have hyJ : y'.1 ∈ J := (hcR y'.1).mpr ⟨y'.2, hyC⟩
            exact (SimpleGraph.Adj.reachable (show H.Adj ⟨x.1, hxJ⟩ ⟨y'.1, hyJ⟩ from hadj)).trans (ih hyC hyJ hzJ)
        exact hlift ⟨u.1, huR⟩ ⟨v.1, hvR⟩ p huC u.2 v.2
      by_contra hnot
      exact caseC_contradiction hd hK hC hq hqC hTF hJC hEven hND hSparse hConn hJne hdeg3 hnot

set_option maxHeartbeats 800000 in
/-- **Proposition 4.2(2) (`\label{prop:sparse-comp}`).** -/
theorem prop_sparse_strict (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hCase2 : IsCase2Component K C q J)
    {useLJ : Bool} {B X : Finset J}
    (hSparse : IsSparseBarrier K q J useLJ B X)
    (hCap : useLJ = true ∨ (B ∪ X).Nonempty) :
    StrictComponentBound K C q J := by
  obtain ⟨hC, hq, hqC, hTF, hJC, hPM, hEven⟩ := case2_component_data hCase2
  refine ⟨prop_sparse_weak_general hd hK hC hq hqC hTF hJC hEven hSparse, ?_⟩
  intro hConv hCompat hND
  have hConv' : InConvexPosition (insert q C) := by
    intro z hz
    have hz' : z ∈ @insert (Fin d → ℝ) (Finset (Fin d → ℝ))
        (@Finset.instInsert _ (fun a b => Classical.propDecidable (a = b))) q C := by
      convert hz using 1; ext x; simp [Finset.mem_insert]
    convert hConv z hz' using 2
    ext x; simp [Finset.mem_erase, Finset.mem_insert]
  have hCompat' : ∃ i ∈ insert q C, ∃ j ∈ insert q C, AreCompatible K i j := by
    rcases hCompat with ⟨i, hi, j, hj, hij⟩
    exact ⟨i, by convert hi using 1; ext x; simp [Finset.mem_insert],
      j, by convert hj using 1; ext x; simp [Finset.mem_insert], hij⟩
  have hND' : NonDomination K (insert q C) C := by
    intro i hi a ha hai
    exact hND i hi a (by convert ha using 1; ext x; simp [Finset.mem_insert]) hai
  have hp := component_patch_accounting hd hK hCase2 hSparse hCap
    hConv' hCompat' hND' hJC hPM hEven
  obtain ⟨Ω, h1, h2, h3, c, hc, hbound⟩ :=
    strict_gain_of_accounting hd hK hC hq hqC hTF hJC hEven hSparse hp
  refine ⟨Ω, h1, h2, h3, c, hc, fun F hF => ?_⟩
  convert hbound F hF using 2
  congr 1; ext x; simp [Finset.mem_union]

/-- **Theorem 1.6 (`\label{thm:sparse}`).** -/
theorem theorem_1_6_proof (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hCase2 : IsCase2Component K C q J)
    {useLJ : Bool} {B X : Finset J}
    (hSparse : IsSparseBarrier K q J useLJ B X) :
    WeakComponentBound K C q J ∧
    ((useLJ = true ∨ (B ∪ X).Nonempty) → StrictComponentBound K C q J) := by
  refine ⟨?_, fun hCap => prop_sparse_strict hd hK hCase2 hSparse hCap⟩
  obtain ⟨hC, hq, hqC, hTF, hJC, _, hEven⟩ := case2_component_data hCase2
  exact prop_sparse_weak_general hd hK hC hq hqC hTF hJC hEven hSparse

end HadwigerCommonVertex.SparseBarrier
