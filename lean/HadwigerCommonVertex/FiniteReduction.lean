-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerCommonVertex.Basic

/-!
# Section 2 (Lemma 2.1): Finite-Sample Envelope Reduction and Exposure
-/

open MeasureTheory Set Finset Filter
open scoped Pointwise ENNReal Classical BigOperators

@[expose] public section

namespace HadwigerCommonVertex.FiniteReduction

variable {d : ℕ}

section FiniteSums

private theorem integral_sum_aux {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ ∧
      (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      simp only [Finset.sum_insert ha]
      exact ⟨hfa.add hfs.1, (integral_add hfa hfs.1).trans
        (congrArg (fun r => (∫ x, f a x ∂μ) + r) hfs.2)⟩

private theorem weighted_layers {ι κ : Type*}
    (G : Finset ι) (V : Finset κ) (a w : ι → ℝ) (y : κ → ℝ)
    (hw : ∀ g ∈ G, 0 ≤ w g) (hy : ∀ v ∈ V, 0 ≤ y v)
    (h : ∀ r : ℝ, 0 < r →
      ∑ g ∈ G.filter (fun g => r ≤ w g), a g ≤
        ((V.filter (fun v => r ≤ y v)).card : ℝ)) :
    ∑ g ∈ G, w g * a g ≤ ∑ v ∈ V, y v := by
  classical
  let φ (a b : ℝ) : ℝ → ℝ :=
    (Set.Ioc 0 b).indicator (fun _ => a)
  have hφ (c b : ℝ) : Integrable (φ c b) volume := by
    unfold φ
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (by simp [Real.volume_Ioc])
  have hφint (c b : ℝ) (hb : 0 ≤ b) :
      (∫ r, φ c b r) = b * c := by
    unfold φ
    rw [integral_indicator measurableSet_Ioc, setIntegral_const]
    simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hb, smul_eq_mul]
  have hleft := integral_sum_aux (μ := volume) G
    (fun g => φ (a g) (w g)) (fun g _ => hφ _ _)
  have hright := integral_sum_aux (μ := volume) V
    (fun v => φ 1 (y v)) (fun v _ => hφ _ _)
  have hpoint :
      (fun r => ∑ g ∈ G, φ (a g) (w g) r) ≤
        (fun r => ∑ v ∈ V, φ 1 (y v) r) := by
    intro r
    by_cases hr : 0 < r
    · simp only [φ, Set.indicator, Set.mem_Ioc, hr, true_and,
        ← Finset.sum_filter]
      simpa using h r hr
    · simp [φ, Set.indicator, hr]
  have hi := integral_mono hleft.1 hright.1 hpoint
  rw [hleft.2, hright.2] at hi
  calc
    ∑ g ∈ G, w g * a g =
        ∑ g ∈ G, ∫ r, φ (a g) (w g) r := by
          apply Finset.sum_congr rfl
          intro g hg
          exact (hφint _ _ (hw g hg)).symm
    _ ≤ ∑ v ∈ V, ∫ r, φ 1 (y v) r := hi
    _ = ∑ v ∈ V, y v := by
          apply Finset.sum_congr rfl
          intro v hv
          rw [hφint _ _ (hy v hv), mul_one]

private theorem weighted_outputs {E : Type*} [AddCommGroup E] [DecidableEq E]
    {U S : Set E} {A : Finset E} {ψ : E → ℝ}
    (hfin : ∀ F : Finset E, (F : Set E) ⊆ U →
      ∑ t ∈ F, ψ t ≤ (((F + A).filter (fun t => t ∉ S)).card : ℝ))
    (G : Finset E) (x : E) (w y : E → ℝ)
    (hw : ∀ g ∈ G, 0 ≤ w g)
    (hy : ∀ v ∈ G + A, 0 ≤ y v)
    (hwy : ∀ g ∈ G, ∀ a ∈ A, x + (g + a) ∉ S → w g ≤ y (g + a)) :
    ∑ g ∈ G, w g * U.indicator ψ (x + g) ≤ ∑ v ∈ G + A, y v := by
  classical
  apply weighted_layers G (G + A) (fun g => U.indicator ψ (x + g)) w y hw hy
  intro r hr
  let L := G.filter (fun g => r ≤ w g)
  let J := L.filter (fun g => x + g ∈ U)
  let F := J.image (fun g => x + g)
  have hFU : (F : Set E) ⊆ U := by
    intro t ht
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_filter.mp hg).2
  have hsum :
      ∑ g ∈ L, U.indicator ψ (x + g) = ∑ t ∈ F, ψ t := by
    unfold F
    rw [Finset.sum_image]
    · unfold J
      symm
      rw [Finset.sum_filter] <;> simp [Set.indicator]
    · intro g hg g' hg' he
      exact add_left_cancel he
  let B := (G + A).filter (fun v => r ≤ y v)
  have hsub :
      (F + A).filter (fun t => t ∉ S) ⊆ B.image (fun v => x + v) := by
    intro t ht
    obtain ⟨ht, htS⟩ := Finset.mem_filter.mp ht
    obtain ⟨u, hu, a, ha, rfl⟩ := Finset.mem_add.mp ht
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hu
    have hgL := (Finset.mem_filter.mp hg).1
    obtain ⟨hgG, hrg⟩ := Finset.mem_filter.mp hgL
    have hout : x + (g + a) ∉ S := by
      rwa [← add_assoc]
    refine Finset.mem_image.mpr ⟨g + a, Finset.mem_filter.mpr ⟨?_, ?_⟩,
      (add_assoc x g a).symm⟩
    · exact Finset.mem_add.mpr ⟨g, hgG, a, ha, rfl⟩
    · exact hrg.trans (hwy g hgG a ha hout)
  have hcard :
      ((F + A).filter (fun t => t ∉ S)).card ≤ B.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  change ∑ g ∈ L, U.indicator ψ (x + g) ≤ (B.card : ℝ)
  rw [hsum]
  exact (hfin F hFU).trans (by exact_mod_cast hcard)

end FiniteSums

section Growth

private theorem expansion_limit {E : Type*} [AddCommGroup E] [DecidableEq E]
    (A : Finset E) (L C : ℝ) (hC : 0 ≤ C)
    (h : ∀ G : Finset E, (G.card : ℝ) * L ≤ ((G + A).card : ℝ) * C) :
    L ≤ C := by
  classical
  by_contra! hLC
  have hCp : 0 < C := by
    by_contra! hc
    have hc0 : C = 0 := le_antisymm hc hC
    have h₀ := h ({0} : Finset E)
    simp [hc0] at h₀
    linarith
  let r := L / C
  have hr : 1 < r := (one_lt_div hCp).mpr hLC
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  let box (n : ℕ) : Finset E :=
    (Finset.univ : Finset (↥A → Fin (n + 1))).image
      (fun c => ∑ a : ↥A, (c a).val • a.val)
  have hstep (n : ℕ) : box n + A ⊆ box (n + 1) := by
    intro x hx
    obtain ⟨t, ht, a, ha, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ht
    let b : ↥A := ⟨a, ha⟩
    let c' : ↥A → Fin (n + 1 + 1) := fun i =>
      ⟨(c i).val + (if i = b then 1 else 0), by
        have hi := (c i).isLt
        split <;> omega⟩
    refine Finset.mem_image.mpr ⟨c', Finset.mem_univ _, ?_⟩
    have hterm (i : ↥A) :
        (c' i).val • i.val =
          (c i).val • i.val + (if i = b then i.val else 0) := by
      change ((c i).val + (if i = b then 1 else 0)) • i.val = _
      by_cases hi : i = b <;> simp [hi, add_smul]
    simp only [hterm, Finset.sum_add_distrib]
    simp [b]
  have hsize (n : ℕ) : (box n).card ≤ (n + 1) ^ A.card := by
    unfold box
    apply le_trans Finset.card_image_le
    simp [Fintype.card_fun]
  have hbig (n : ℕ) : r ^ n ≤ ((box n).card : ℝ) := by
    induction n with
    | zero =>
        have hne : (box 0).Nonempty := by
          exact ⟨_, Finset.mem_image.mpr
            ⟨(fun _ => (0 : Fin 1)), Finset.mem_univ _, rfl⟩⟩
        rw [pow_zero]
        exact_mod_cast Finset.card_pos.mpr hne
    | succ n ih =>
        rw [pow_succ']
        refine (mul_le_mul_of_nonneg_left ih hr0.le).trans ?_
        change L / C * ((box n).card : ℝ) ≤ _
        rw [div_mul_eq_mul_div, div_le_iff₀ hCp, mul_comm L]
        refine (h (box n)).trans (mul_le_mul_of_nonneg_right ?_ hC)
        exact_mod_cast Finset.card_le_card (hstep n)
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt A.card hr
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ A.card / r ^ n < 1 / r :=
    hlim.eventually (gt_mem_nhds (one_div_pos.mpr hr0))
  obtain ⟨n, hn, hnpos⟩ := (hev.and (eventually_ge_atTop 1)).exists
  obtain _ | n := n
  · omega
  · have hb := hbig n
    have hs : ((box n).card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ A.card := by
      exact_mod_cast hsize n
    have hh := (div_lt_div_iff₀ (pow_pos hr0 (n + 1)) hr0).mp hn
    rw [one_mul, pow_succ] at hh
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (hb.trans hs) hr0.le)) hh

end Growth

section Partition

universe u

variable {E : Type u} [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

private theorem exists_cell_partition (G V : Finset E) (f : E → ℝ)
    (hf : Measurable f) (hfr : (Set.range f).Finite)
    (S : Set E) (hS : MeasurableSet S) :
    ∃ (ι : Type u) (_ : Fintype ι) (p : E → ι),
      (∀ i, MeasurableSet {x | p x = i}) ∧
      (∀ x y, p x = p y → ∀ g ∈ G, f (x + g) = f (y + g)) ∧
      (∀ x y, p x = p y → ∀ v ∈ V, (x + v ∈ S ↔ y + v ∈ S)) := by
  classical
  letI := hfr.fintype
  let p : E → (↥G → ↥(Set.range f)) × (↥V → Bool) := fun x =>
    (fun g => ⟨f (x + g.val), Set.mem_range_self _⟩,
     fun v => if x + v.val ∈ S then true else false)
  refine ⟨(↥G → ↥(Set.range f)) × (↥V → Bool), inferInstance, p, ?_, ?_, ?_⟩
  · have hp : Measurable p := by
      unfold p
      apply Measurable.prodMk
      · apply measurable_pi_lambda
        intro g
        exact (hf.comp (measurable_id.add_const g.val)).subtype_mk
      · apply measurable_pi_lambda
        intro v
        exact Measurable.ite (hS.preimage (measurable_id.add_const v.val))
          measurable_const measurable_const
    intro i
    exact hp (measurableSet_singleton i)
  · intro x y hxy g hg
    have he := congrFun (congrArg Prod.fst hxy) (⟨g, hg⟩ : ↥G)
    exact congrArg Subtype.val he
  · intro x y hxy v hv
    have he := congrFun (congrArg Prod.snd hxy) (⟨v, hv⟩ : ↥V)
    by_cases hx : x + v ∈ S <;> by_cases hy : y + v ∈ S <;>
      simp [p, hx, hy] at he ⊢

private theorem integral_partition {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (p : X → ι) (hp : ∀ i, MeasurableSet {x | p x = i})
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) :
    (∑ i : ι, ∫ x in {x | p x = i}, f x ∂μ) = ∫ x, f x ∂μ := by
  classical
  let F (i : ι) := {x | p x = i}.indicator f
  have hF (i : ι) : Integrable (F i) μ := hf.indicator (hp i)
  have hsum := integral_sum_aux (μ := μ) Finset.univ F (fun i _ => hF i)
  calc
    (∑ i : ι, ∫ x in {x | p x = i}, f x ∂μ) =
        ∑ i : ι, ∫ x, F i x ∂μ := by
          apply Finset.sum_congr rfl
          intro i hi
          exact (integral_indicator (hp i)).symm
    _ = ∫ x, ∑ i : ι, F i x ∂μ := hsum.2.symm
    _ = ∫ x, f x ∂μ := by
          apply integral_congr_ae
          filter_upwards with x
          simp [F, Set.indicator]

private theorem finite_range_indicator {X : Type*} (U : Set X) (ψ : X → ℝ)
    (hψ : (Set.range ψ).Finite) :
    (Set.range (U.indicator ψ)).Finite := by
  classical
  apply (hψ.insert 0).subset
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ U
  · simp [Set.indicator, hx]
  · simp [Set.indicator, hx]

private theorem integrable_finite_range {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (ψ : X → ℝ)
    (hψ : Measurable ψ) (hfin : (Set.range ψ).Finite) :
    Integrable ψ μ := by
  obtain ⟨C, hC⟩ := (hfin.image (fun r : ℝ => ‖r‖)).bddAbove
  apply Integrable.of_bound hψ.aestronglyMeasurable C
  filter_upwards with x
  exact hC ⟨ψ x, Set.mem_range_self x, rfl⟩

end Partition

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

set_option maxHeartbeats 1200000 in
private theorem transfer_box [DecidableEq E]
    {U S : Set E} (hU : MeasurableSet U) (hS : MeasurableSet S)
    {A : Finset E} (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : ∀ a ∈ A, translateMeasure μ a ≤ ν)
    (ψ : E → ℝ) (hψ : Measurable ψ) (hfr : (Set.range ψ).Finite)
    (hfin : ∀ F : Finset E, (F : Set E) ⊆ U →
      ∑ t ∈ F, ψ t ≤ (((F + A).filter (fun t => t ∉ S)).card : ℝ))
    (G : Finset E) :
    (G.card : ℝ) * (∫ t in U, ψ t ∂μ) ≤
      ((G + A).card : ℝ) * (ν Sᶜ).toReal := by
  classical
  let f := U.indicator ψ
  have hf : Measurable f := hψ.indicator hU
  have hff : (Set.range f).Finite := finite_range_indicator U ψ hfr
  have hfi : Integrable f μ := integrable_finite_range μ f hf hff
  obtain ⟨ι, hι, p, hp, hpf, hpS⟩ :=
    exists_cell_partition G (G + A) f hf hff S hS
  letI : Fintype ι := hι
  let D (i : ι) (g : E) := {t | p (t - g) = i}
  have hD (i : ι) (g : E) : MeasurableSet (D i g) :=
    (hp i).preimage (measurable_id.sub_const g)
  let ρ := ν.restrict Sᶜ
  have hcell (i : ι) :
      (∑ g ∈ G, ∫ t in D i g, f t ∂μ) ≤
        ∑ v ∈ G + A, ∫ _t in D i v, (1 : ℝ) ∂ρ := by
    by_cases hi : ∃ x, p x = i
    · obtain ⟨x, hx⟩ := hi
      let w (g : E) := (μ (D i g)).toReal
      let y (v : E) := (ρ (D i v)).toReal
      have hw (g : E) (_ : g ∈ G) : 0 ≤ w g := ENNReal.toReal_nonneg
      have hy (v : E) (_ : v ∈ G + A) : 0 ≤ y v := ENNReal.toReal_nonneg
      have hwy : ∀ g ∈ G, ∀ a ∈ A, x + (g + a) ∉ S → w g ≤ y (g + a) := by
        intro g hg a ha hout
        have hva : g + a ∈ G + A :=
          Finset.mem_add.mpr ⟨g, hg, a, ha, rfl⟩
        have hsub :
            D i g ⊆ (fun t => t + a) ⁻¹' (D i (g + a) ∩ Sᶜ) := by
          intro t ht
          change p (t - g) = i at ht
          have he : t + a - (g + a) = t - g := by abel
          have hout' : t + a ∉ S := by
            have hs := hpS (t - g) x (ht.trans hx.symm) (g + a) hva
            rw [show t - g + (g + a) = t + a by abel] at hs
            exact fun h => hout (hs.mp h)
          exact ⟨by change p (t + a - (g + a)) = i; rwa [he], hout'⟩
        have hmeas : MeasurableSet (D i (g + a) ∩ Sᶜ) :=
          (hD i _).inter hS.compl
        have hle : μ (D i g) ≤ ρ (D i (g + a)) := by
          change μ (D i g) ≤ (ν.restrict Sᶜ) (D i (g + a))
          rw [Measure.restrict_apply (hD i _)]
          calc
            μ (D i g) ≤
                μ ((fun t => t + a) ⁻¹' (D i (g + a) ∩ Sᶜ)) :=
                  measure_mono hsub
            _ = translateMeasure μ a (D i (g + a) ∩ Sᶜ) := by
                  have hshift : Measurable (fun t : E => t + a) :=
                    measurable_id.add_const a
                  rw [translateMeasure, Measure.map_apply hshift hmeas]
            _ ≤ ν (D i (g + a) ∩ Sᶜ) :=
                  (Measure.le_iff.mp (hν a ha)) _ hmeas
        exact ENNReal.toReal_mono (measure_ne_top ρ _) hle
      have hweighted := weighted_outputs hfin G x w y hw hy hwy
      have hleft (g : E) (hg : g ∈ G) :
          (∫ t in D i g, f t ∂μ) = w g * f (x + g) := by
        have hconst : ∀ t ∈ D i g, f t = f (x + g) := by
          intro t ht
          change p (t - g) = i at ht
          have he := hpf (t - g) x (ht.trans hx.symm) g hg
          simpa using he
        calc
          (∫ t in D i g, f t ∂μ) =
              ∫ _t in D i g, f (x + g) ∂μ :=
                setIntegral_congr_fun (hD i g) hconst
          _ = w g * f (x + g) := by
                rw [setIntegral_const]
                simp [w, Measure.real, smul_eq_mul]
      have hright (v : E) :
          (∫ _t in D i v, (1 : ℝ) ∂ρ) = y v := by
        rw [setIntegral_const]
        simp [y, Measure.real, smul_eq_mul]
      calc
        (∑ g ∈ G, ∫ t in D i g, f t ∂μ) =
            ∑ g ∈ G, w g * f (x + g) :=
              Finset.sum_congr rfl hleft
        _ ≤ ∑ v ∈ G + A, y v := hweighted
        _ = ∑ v ∈ G + A, ∫ _t in D i v, (1 : ℝ) ∂ρ :=
              Finset.sum_congr rfl (fun v _ => (hright v).symm)
    · have hempty (g : E) : D i g = ∅ := by
        ext t
        simp only [D, Set.mem_setOf_eq, Set.notMem_empty, iff_false]
        exact fun ht => hi ⟨t - g, ht⟩
      simp [hempty]
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => hcell i)
  have hleft (g : E) :
      (∑ i : ι, ∫ t in D i g, f t ∂μ) = ∫ t in U, ψ t ∂μ := by
    calc
      (∑ i : ι, ∫ t in D i g, f t ∂μ) = ∫ t, f t ∂μ :=
        integral_partition (fun t => p (t - g)) (fun i => hD i g) hfi
      _ = ∫ t in U, ψ t ∂μ := integral_indicator hU
  have hright (v : E) :
      (∑ i : ι, ∫ _t in D i v, (1 : ℝ) ∂ρ) = (ν Sᶜ).toReal := by
    calc
      (∑ i : ι, ∫ _t in D i v, (1 : ℝ) ∂ρ) =
          ∫ _t, (1 : ℝ) ∂ρ :=
            integral_partition (fun t => p (t - v)) (fun i => hD i v)
              (integrable_const (1 : ℝ))
      _ = (ν Sᶜ).toReal := by
            simp [integral_const, Measure.real, ρ, smul_eq_mul]
  calc
    (G.card : ℝ) * (∫ t in U, ψ t ∂μ) =
        ∑ g ∈ G, ∑ i : ι, ∫ t in D i g, f t ∂μ := by
          simp only [hleft, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ i : ι, ∑ g ∈ G, ∫ t in D i g, f t ∂μ :=
          Finset.sum_comm
    _ ≤ ∑ i : ι, ∑ v ∈ G + A, ∫ _t in D i v, (1 : ℝ) ∂ρ := hsum
    _ = ∑ v ∈ G + A, ∑ i : ι, ∫ _t in D i v, (1 : ℝ) ∂ρ :=
          Finset.sum_comm
    _ = ((G + A).card : ℝ) * (ν Sᶜ).toReal := by
          simp only [hright, Finset.sum_const, nsmul_eq_mul]

private theorem measurable_add_finset {U : Set E} (hU : MeasurableSet U)
    (Q : Finset E) : MeasurableSet (U + (Q : Set E)) := by
  classical
  have he :
      U + (Q : Set E) = ⋃ q : ↥Q, (fun t : E => t - q.val) ⁻¹' U := by
    ext t
    constructor
    · intro ht
      obtain ⟨u, hu, q, hq, rfl⟩ := Set.mem_add.mp ht
      refine Set.mem_iUnion.mpr ⟨⟨q, hq⟩, ?_⟩
      simpa using hu
    · intro ht
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp ht
      exact Set.mem_add.mpr ⟨t - q.val, hq, q.val, q.property, sub_add_cancel _ _⟩
  rw [he]
  exact MeasurableSet.iUnion (fun q =>
    hU.preimage (measurable_id.sub_const q.val))

private theorem exists_finite_majorant (μ : Measure E) [IsProbabilityMeasure μ]
    (Y : Finset E) :
    ∃ ν : Measure E, (∀ a ∈ Y, translateMeasure μ a ≤ ν) ∧ ν Set.univ ≠ ⊤ := by
  classical
  induction Y using Finset.induction_on with
  | empty =>
      exact ⟨0, by simp, by simp⟩
  | @insert a Y ha ih =>
      obtain ⟨ν, hν, hνf⟩ := ih
      refine ⟨translateMeasure μ a + ν, ?_, ?_⟩
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · apply Measure.le_iff.mpr
          intro s hs
          rw [Measure.add_apply]
          exact le_add_right le_rfl
        · apply Measure.le_iff.mpr
          intro s hs
          rw [Measure.add_apply]
          exact ((Measure.le_iff.mp (hν b hb)) s hs).trans
            (le_add_left le_rfl)
      · rw [Measure.add_apply]
        apply ENNReal.add_ne_top.mpr
        refine ⟨?_, hνf⟩
        have hshift : Measurable (fun t : E => t + a) :=
          measurable_id.add_const a
        rw [translateMeasure, Measure.map_apply hshift MeasurableSet.univ]
        simp

private theorem envelope_lower_of_majorants
    (μ : Measure E) [IsProbabilityMeasure μ] (Y : Finset E) (c : ℝ)
    (h : ∀ ν : Measure E, IsFiniteMeasure ν →
      (∀ a ∈ Y, translateMeasure μ a ≤ ν) → c ≤ (ν Set.univ).toReal) :
    c ≤ translateEnvelope μ (Y : Set E) := by
  classical
  let R : Set ℝ≥0∞ := {r | ∃ ν : Measure E,
    (∀ a ∈ Y, translateMeasure μ a ≤ ν) ∧ ν Set.univ = r}
  obtain ⟨ν₀, hν₀, hν₀f⟩ := exists_finite_majorant μ Y
  have hm : ν₀ Set.univ ∈ R := ⟨ν₀, hν₀, rfl⟩
  have htop : sInf R ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (sInf_le hm) (lt_top_iff_ne_top.mpr hν₀f))
  change c ≤ (sInf R).toReal
  apply (ENNReal.ofReal_le_iff_le_toReal htop).mp
  apply le_sInf
  rintro r ⟨ν, hν, rfl⟩
  by_cases hf : ν Set.univ = ⊤
  · rw [hf]
    exact le_top
  · haveI : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hf⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hf).mpr (h ν inferInstance hν)

private theorem envelope_restrict_bound
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    {U : Set E} (hU : MeasurableSet U) (hμ : μ U = 1)
    (Q : Finset E) (hν : ∀ q ∈ Q, translateMeasure μ q ≤ ν) :
    translateEnvelope μ (Q : Set E) ≤ (ν (U + (Q : Set E))).toReal := by
  classical
  let S := U + (Q : Set E)
  have hS : MeasurableSet S := measurable_add_finset hU Q
  have hzero : μ Uᶜ = 0 := by
    rw [measure_compl hU (measure_ne_top μ U), hμ, measure_univ, tsub_self]
  have hdom : ∀ q ∈ Q, translateMeasure μ q ≤ ν.restrict S := by
    intro q hq
    have hnull : translateMeasure μ q Sᶜ = 0 := by
      have hshift : Measurable (fun t : E => t + q) :=
        measurable_id.add_const q
      rw [translateMeasure, Measure.map_apply hshift hS.compl]
      apply measure_mono_null _ hzero
      intro t ht htu
      exact ht (Set.mem_add.mpr ⟨t, htu, q, hq, rfl⟩)
    have hae : ∀ᵐ t ∂translateMeasure μ q, t ∈ S :=
      ae_iff.mpr hnull
    calc
      translateMeasure μ q = (translateMeasure μ q).restrict S :=
        (Measure.restrict_eq_self_of_ae_mem hae).symm
      _ ≤ ν.restrict S := Measure.restrict_mono (Set.Subset.refl S) (hν q hq)
  unfold translateEnvelope
  apply ENNReal.toReal_mono (measure_ne_top ν _)
  apply sInf_le
  exact ⟨ν.restrict S, hdom, by simp [S]⟩

end Transfer

/-- **Lemma 2.1(1) (`\label{lem:finite}`):** Finite-sample lattice-box Fubini reduction for a
bounded finite-valued Borel function `ψ : (Fin d → ℝ) → ℝ`. -/
theorem lemma_finite_reduction (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Q A : Finset (Fin d → ℝ)}
    (hQ : (Q : Set (Fin d → ℝ)) ⊆ frontier K)
    (hA : (A : Set (Fin d → ℝ)) ⊆ frontier K)
    (hDisj : Disjoint Q A)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1)
    (ψ : (Fin d → ℝ) → ℝ)
    (hψ_meas : Measurable ψ)
    (hψ_fin : (Set.range ψ).Finite)
    (hfin : ∀ F : Finset (Fin d → ℝ), (F : Set (Fin d → ℝ)) ⊆ interior K →
      ∑ t ∈ F, ψ t ≤
        (((F + A).filter (fun x => x ∉ interior K + (Q : Set (Fin d → ℝ)))).card : ℝ)) :
    IntegrableOn ψ (interior K) μ ∧
    (∫ t in interior K, ψ t ∂μ) ≤
      translateEnvelope μ ((Q ∪ A : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) -
        translateEnvelope μ (Q : Set (Fin d → ℝ)) := by
  classical
  have hi := integrable_finite_range μ ψ hψ_meas hψ_fin
  refine ⟨hi.integrableOn, ?_⟩
  let S := interior K + (Q : Set (Fin d → ℝ))
  have hU : MeasurableSet (interior K) := isOpen_interior.measurableSet
  have hS : MeasurableSet S := measurable_add_finset hU Q
  rw [le_sub_iff_add_le]
  apply envelope_lower_of_majorants μ (Q ∪ A)
  intro ν hνf hν
  letI : IsFiniteMeasure ν := hνf
  have hνQ : ∀ q ∈ Q, translateMeasure μ q ≤ ν :=
    fun q hq => hν q (Finset.mem_union.mpr (Or.inl hq))
  have hνA : ∀ a ∈ A, translateMeasure μ a ≤ ν :=
    fun a ha => hν a (Finset.mem_union.mpr (Or.inr ha))
  have hleft :
      (∫ t in interior K, ψ t ∂μ) ≤ (ν Sᶜ).toReal := by
    apply expansion_limit A _ _ ENNReal.toReal_nonneg
    intro G
    exact transfer_box hU hS μ ν hνA ψ hψ_meas hψ_fin hfin G
  have hright : translateEnvelope μ (Q : Set (Fin d → ℝ)) ≤ (ν S).toReal :=
    envelope_restrict_bound μ ν hU hμ Q hνQ
  calc
    (∫ t in interior K, ψ t ∂μ) + translateEnvelope μ (Q : Set (Fin d → ℝ)) ≤
        (ν Sᶜ).toReal + (ν S).toReal := add_le_add hleft hright
    _ = (ν Set.univ).toReal := by
          rw [add_comm, ← ENNReal.toReal_add (measure_ne_top ν S)
            (measure_ne_top ν Sᶜ), measure_add_measure_compl hS]

private theorem strict_max_of_not_mem_hull
    {Z : Finset (Fin d → ℝ)} {z : Fin d → ℝ}
    (hconv : z ∉ convexHull ℝ ((Z.erase z : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) :
    ∃ ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ w ∈ Z, w ≠ z → ℓ w < ℓ z := by
  classical
  have hpoly : IsPolytope
      (convexHull ℝ ((Z.erase z : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) :=
    ⟨Z.erase z, rfl⟩
  have hc : IsClosed
      (convexHull ℝ ((Z.erase z : Finset (Fin d → ℝ)) : Set (Fin d → ℝ))) :=
    (HadwigerNoTriple.IsPolytope.isCompact (isPolytope_iff_nt.mp hpoly)).isClosed
  obtain ⟨f, u, hzu, hu⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hc hconv
  refine ⟨-f.toLinearMap, ?_⟩
  intro w hw hwz
  have hw' : w ∈ convexHull ℝ ((Z.erase z : Finset (Fin d → ℝ)) :
      Set (Fin d → ℝ)) :=
    subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hwz, hw⟩)
  change -f w < -f z
  exact neg_lt_neg (hzu.trans (hu w hw'))

private theorem singleton_face_bound {E : Type*} [AddCommGroup E]
    (Q : Finset E) (z : E) (hz : z ∉ Q) (G : Finset E) :
    ((0 : ℝ) + 1) * (G.card : ℝ) ≤
      ((G + ({z} : Finset E)).card : ℝ) -
        ((G + (({z} : Finset E) ∩ Q)).card : ℝ) := by
  classical
  have he : ({z} : Finset E) ∩ Q = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    rintro ⟨rfl, hx⟩
    exact hz hx
  have hcard : G.card ≤ (G + ({z} : Finset E)).card := by
    calc
      G.card = (G.image (fun g => g + z)).card :=
        (Finset.card_image_of_injective G
          (show Function.Injective (fun g : E => g + z) from
            fun _ _ h => add_right_cancel h)).symm
      _ ≤ (G + ({z} : Finset E)).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_add.mpr ⟨g, hg, z, Finset.mem_singleton_self z, rfl⟩
  rw [he]
  simpa using (Nat.cast_le.mpr hcard :
    (G.card : ℝ) ≤ ((G + ({z} : Finset E)).card : ℝ))

/-- **Lemma 2.1(2) (`\label{lem:finite}`):** Strict exposure gain: if `z ∈ Z` does not lie in
`conv(Z \ {z})` and `μ` has full interior support on `K`, then `V_μ(Z \ {z}) < V_μ(Z)`. -/
theorem lemma_finite_exposure (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Z : Finset (Fin d → ℝ)} {z : Fin d → ℝ}
    (hZ : (Z : Set (Fin d → ℝ)) ⊆ frontier K)
    (hz : z ∈ Z)
    (hconv : z ∉ convexHull ℝ ((Z.erase z : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1)
    (hsupp : HasFullInteriorSupport K μ) :
    translateEnvelope μ ((Z.erase z : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) <
      translateEnvelope μ (Z : Set (Fin d → ℝ)) := by
  classical
  obtain ⟨ℓ, hℓ⟩ := strict_max_of_not_mem_hull hconv
  have hT : ∀ y ∈ Z, y ∈ ({z} : Finset (Fin d → ℝ)) ↔
      ∀ w ∈ Z, ℓ w ≤ ℓ y := by
    intro y hy
    constructor
    · intro h
      obtain rfl := Finset.mem_singleton.mp h
      intro w hw
      by_cases he : w = y
      · exact le_of_eq (congrArg ℓ he)
      · exact (hℓ w hw he).le
    · intro h
      apply Finset.mem_singleton.mpr
      by_contra hne
      exact (not_lt_of_ge (h z hz)) (hℓ y hy hne)
  have hmiss : z ∉ Z.erase z := by simp
  have hTY : ({z} : Finset (Fin d → ℝ)) ⊆ Z :=
    Finset.singleton_subset_iff.mpr hz
  obtain ⟨γ, hγ, hgain⟩ :=
    HadwigerNoTriple.MeasurePass.lemma_N_threshold
      (isConvexBody_iff_nt.mp hK)
      (Finset.erase_subset z Z) ⟨z, hz⟩
      0 le_rfl (fun G _ => by
        rw [zero_mul]
        exact Nat.cast_nonneg _)
      ℓ {z} (Finset.singleton_nonempty z)
      hT hTY 1 zero_lt_one
      (fun G _ => singleton_face_bound (Z.erase z) z hmiss G)
  have hg := hgain μ inferInstance hμ
  rw [translateEnvelope_eq_nt, translateEnvelope_eq_nt]
  linarith

/-- **Theorem 1.1(1) (`\label{thm:polytopes}` part 1):** Immediate from `[D]` Theorem 1.1
(`HadwigerNoTriple.UniformGap.theorem_1_1_proof`) and `lemma_finite_exposure`. -/
theorem theorem_1_1_part1 (hd : 1 ≤ d) {P : Set (Fin d → ℝ)}
    (hP : IsConvexBody P) (hPoly : IsPolytope P)
    {q : Fin d → ℝ} (hq : q ∈ P.extremePoints ℝ)
    (hNoTriple : NoLitTriple P (P.extremePoints ℝ \ {q})) :
    illuminationNumber P ≤ 2 ^ d := by
  classical
  let C := P.extremePoints ℝ \ {q}
  have hPn := isConvexBody_iff_nt.mp hP
  have hPolyn := isPolytope_iff_nt.mp hPoly
  have hfront : P.extremePoints ℝ ⊆ frontier P :=
    HadwigerNoTriple.IsConvexBody.extremePoints_subset_frontier hd hPn
  have hC : C ⊆ frontier P := fun _ hx => hfront hx.1
  have hCP : C ⊆ P :=
    hC.trans (HadwigerNoTriple.IsConvexBody.frontier_subset hPn)
  have hNT : HadwigerNoTriple.NoLitTriple P C :=
    noLitTriple_iff_nt.mp hNoTriple
  have hmain := HadwigerNoTriple.UniformGap.theorem_1_1_proof hd hPn hC hNT
  have hle : HadwigerNoTriple.minLights P C ≤ 2 ^ d := by
    exact_mod_cast (hmain.2.1.1.trans hmain.2.1.2)
  have hne : HadwigerNoTriple.minLights P C ≠ 2 ^ d := by
    intro he
    have hsub := (hmain.2.2.2.mp he).2
    have hqc : q ∈ C := hsub hq
    exact hqc.2 (Set.mem_singleton q)
  have hlt : HadwigerNoTriple.minLights P C < 2 ^ d :=
    lt_of_le_of_ne hle hne
  have hdim : 1 ≤ Module.finrank ℝ (Fin d → ℝ) := by
    simpa using hd
  obtain ⟨U, hcard, hU⟩ :=
    HadwigerNoTriple.exists_minLights_attained hdim hPn hCP
  obtain ⟨t, ht⟩ := hP.2.2
  have hqt : q ≠ t := by
    intro he
    subst t
    exact (hfront hq).2 ht
  have hlight : HadwigerNoTriple.Illuminates P (t - q) q :=
    HadwigerNoTriple.illuminates_sub_of_mem_interior hqt ht
  have hall : HadwigerNoTriple.IlluminatesSet P (insert (t - q) U)
      (P.extremePoints ℝ) := by
    intro x hx
    by_cases he : x = q
    · subst x
      exact ⟨t - q, Finset.mem_insert_self _ _, hlight⟩
    · have hxC : x ∈ C := ⟨hx, fun h => he (Set.mem_singleton_iff.mp h)⟩
      obtain ⟨u, hu, hlu⟩ := hU x hxC
      exact ⟨u, Finset.mem_insert_of_mem hu, hlu⟩
  rw [illuminationNumber_eq_nt,
    ← HadwigerNoTriple.minLights_extremePoints_eq_illuminationNumber hd hPn hPolyn]
  calc
    HadwigerNoTriple.minLights P (P.extremePoints ℝ) ≤
        (insert (t - q) U).card :=
          HadwigerNoTriple.minLights_le_of_illuminatesSet hall
    _ ≤ U.card + 1 := Finset.card_insert_le _ _
    _ = HadwigerNoTriple.minLights P C + 1 := by rw [hcard]
    _ ≤ 2 ^ d := Nat.succ_le_of_lt hlt

end HadwigerCommonVertex.FiniteReduction
