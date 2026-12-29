-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Core Definitions for Hadwiger Illumination When Compatible Triples Share Two Vertices

All definitions referenced by the 7 main results of version 1 of the paper live in this single file:
- Convex bodies (`IsConvexBody`), polytopes (`IsPolytope`), parallelotopes (`IsParallelotope`),
  convex position (`InConvexPosition`), and full interior support (`HasFullInteriorSupport`).
- Illumination (`Illuminates`, `IlluminatesSet`, `minLights`, `illuminationNumber`),
  compatibility (`AreCompatible`, `compatGraph`, `IsTriangleFree`), antipodality (`AreAntipodal`),
  no-lit-triple sets (`NoLitTriple`), and supported pairs (`IsSupportedPair`).
- Translate measures (`translateMeasure`), envelope mass (`translateEnvelope`),
  and strictness hypotheses (`StrictnessHypotheses`).
- Unblocked subgraph (`unblockedGraph`), inactive/active sets (`inactiveSet`, `activeSet`),
  odd-order connected components (`oddComponentsCount`), odd girth (`oddGirth`),
  slot eligibility (`SlotEligible`), slot penalty (`slotPenalty`), and contact count (`betaCount`).
- Matchings (`IsGraphMatching`, `IsPerfectGraphMatching`, `HasPerfectMatching`,
  `IsMaximumMatching`), allowed edges (`IsAllowedEdge`, `allowedSubgraph`), and
  Gallai–Edmonds decomposition (`geExposable`, `geNeighbors`, `geRemainder`).
- Component bounds (`WeakComponentBound`, `StrictComponentBound`), non-domination (`NonDomination`),
  and the component criteria (`SatisfiesVcoverCriterion`,
  `IsSparseBarrier`, `SatisfiesSidesCriterion`).
-/

open MeasureTheory Set
open scoped Pointwise ENNReal Classical

@[expose] public section

namespace HadwigerCommonVertex

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex body in a real normed space: a compact convex set with nonempty interior. -/
def IsConvexBody (K : Set E) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- A nonzero vector `u` illuminates `x` in `K` when `x + s • u ∈ interior K` for some `s > 0`. -/
def Illuminates (K : Set E) (u x : E) : Prop :=
  u ≠ 0 ∧ ∃ s : ℝ, 0 < s ∧ x + s • u ∈ interior K

/-- A finite set of directions `U` illuminates every point of `X` in `K`. -/
def IlluminatesSet (K : Set E) (U : Finset E) (X : Set E) : Prop :=
  ∀ x ∈ X, ∃ u ∈ U, Illuminates K u x

/-- Minimum number `m(X)` of directions illuminating all points of `X` in `K`, with `m(∅) = 0`. -/
noncomputable def minLights (K : Set E) (X : Set E) : ℕ :=
  sInf {n : ℕ | ∃ U : Finset E, U.card ≤ n ∧ IlluminatesSet K U X}

/-- The illumination number `I(K) = m(∂K)` of a convex body `K`. -/
noncomputable def illuminationNumber (K : Set E) : ℕ :=
  minLights K (frontier K)

/-- A set `T` of targets is lit if a single direction illuminates every point of `T`. -/
def IsLitSet (K : Set E) (T : Set E) : Prop :=
  ∃ u : E, ∀ x ∈ T, Illuminates K u x

/-- Two distinct targets `x, y` are compatible if some direction illuminates both. -/
def AreCompatible (K : Set E) (x y : E) : Prop :=
  x ≠ y ∧ ∃ u : E, Illuminates K u x ∧ Illuminates K u y

/-- Two points `x, y ∈ K` are antipodal in `K` if some linear functional attains its minimum
on `K` at `x` and its strictly larger maximum on `K` at `y`. -/
def AreAntipodal (K : Set E) (x y : E) : Prop :=
  x ∈ K ∧ y ∈ K ∧ ∃ ℓ : E →ₗ[ℝ] ℝ, ℓ x < ℓ y ∧ ∀ z ∈ K, ℓ x ≤ ℓ z ∧ ℓ z ≤ ℓ y

/-- No direction illuminates three distinct points of `X` in `K`. -/
def NoLitTriple (K : Set E) (X : Set E) : Prop :=
  ∀ u : E, ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X,
    Illuminates K u x → Illuminates K u y → Illuminates K u z →
      x = y ∨ x = z ∨ y = z

/-- A convex polytope is the convex hull of a finite set of points. -/
def IsPolytope (K : Set E) : Prop :=
  ∃ S : Finset E, K = convexHull ℝ (S : Set E)

/-- A finite set `Z` is in convex position if no `z ∈ Z` lies in `conv(Z \ {z})`. -/
def InConvexPosition (Z : Finset E) : Prop :=
  ∀ z ∈ Z, z ∉ convexHull ℝ ((Z.erase z : Finset E) : Set E)

/-- The compatibility graph `G` on a finite target set `S`: distinct points are adjacent when
they share a common illuminating direction in `K`. -/
def compatGraph (K : Set E) (S : Finset E) : SimpleGraph S where
  Adj x y := AreCompatible K x.1 y.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨u, hu1, hu2⟩ := h.2; ⟨u, hu2, hu1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A simple graph is triangle-free. -/
def IsTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c

/-- An edge `{x, y}` is supported by `q` (a supported pair of `q`) if `x ≠ y` and `{x, y, q}`
is lit by a single direction. -/
def IsSupportedPair (K : Set E) (q x y : E) : Prop :=
  x ≠ y ∧ ∃ u : E, Illuminates K u x ∧ Illuminates K u y ∧ Illuminates K u q

/-- The unblocked subgraph `H ⊆ G` on `A` relative to contacts `Q`: keeps compatible pairs
`x, y ∈ A` with `x + y - q ∉ K` for every `q ∈ Q`. -/
def unblockedGraph (K : Set E) (Q A : Finset E) : SimpleGraph A where
  Adj x y := AreCompatible K x.1 y.1 ∧ ∀ q ∈ Q, x.1 + y.1 - q ∉ K
  symm := ⟨fun _ _ h =>
    ⟨⟨h.1.1.symm, let ⟨u, hu1, hu2⟩ := h.1.2; ⟨u, hu2, hu1⟩⟩,
     fun q hq => by simpa [add_comm] using h.2 q hq⟩⟩
  loopless := ⟨fun _ h => h.1.1 rfl⟩

/-- For a single contact `q`, the graph `L_J` on `J` formed by `H[J]` together with all
supported pairs of `q` inside `J`. -/
def supportedUnblockedGraph (K : Set E) (q : E) (J : Finset E) : SimpleGraph J where
  Adj x y := (AreCompatible K x.1 y.1 ∧ x.1 + y.1 - q ∉ K) ∨ IsSupportedPair K q x.1 y.1
  symm := ⟨fun _ _ h => h.elim
    (fun h => Or.inl ⟨⟨h.1.1.symm, let ⟨u, hu1, hu2⟩ := h.1.2; ⟨u, hu2, hu1⟩⟩,
      by simpa [add_comm] using h.2⟩)
    (fun h => Or.inr ⟨h.1.symm, let ⟨u, hu1, hu2, hu3⟩ := h.2; ⟨u, hu2, hu1, hu3⟩⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.1.1 rfl) (fun h => h.1 rfl)⟩

end Geometry

section EuclideanDefs

/-- The standard unit cube `[0, 1]^d` in `ℝ^d = Fin d → ℝ`. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- A parallelotope in `ℝ^d` is an invertible affine image of the unit cube `[0, 1]^d`. -/
def IsParallelotope {d : ℕ} (K : Set (Fin d → ℝ)) : Prop :=
  ∃ e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ), e '' unitCube d = K

end EuclideanDefs

section MeasureDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The translate `μ_x` of a measure `μ` by `x`, i.e., the pushforward of `μ` under `t ↦ t + x`. -/
noncomputable def translateMeasure (μ : Measure E) (x : E) : Measure E :=
  μ.map (fun t => t + x)

/-- The envelope mass `V_μ(Y)`: the infimum of `ν(univ)` over all measures `ν` majorizing
`μ_x` for every `x ∈ Y`. Vanishes for `Y = ∅`. -/
noncomputable def translateEnvelope (μ : Measure E) (Y : Set E) : ℝ :=
  (sInf {r : ℝ≥0∞ | ∃ ν : Measure E,
    (∀ x ∈ Y, translateMeasure μ x ≤ ν) ∧ ν Set.univ = r}).toReal

/-- A measure `μ` has full interior support on `K` if `μ(Ω) > 0` for every nonempty open
`Ω ⊆ interior K`. -/
def HasFullInteriorSupport (K : Set E) (μ : Measure E) : Prop :=
  ∀ Ω : Set E, IsOpen Ω → Ω ⊆ interior K → Ω.Nonempty → 0 < μ Ω

/-- The strictness hypotheses for `(Z, μ)`: `Z` is in convex position, contains at least one
compatible pair, and `μ` has full interior support on `K`. -/
def StrictnessHypotheses (K : Set E) (Z : Finset E) (μ : Measure E) : Prop :=
  InConvexPosition Z ∧ (∃ i ∈ Z, ∃ j ∈ Z, AreCompatible K i j) ∧ HasFullInteriorSupport K μ

end MeasureDefs

section GraphMatchingDefs

variable {V : Type*}

/-- Number `odd(F)` of odd-order connected components of a simple graph `F` on a finite type.
Vanishes on the empty type. -/
noncomputable def oddComponentsCount (F : SimpleGraph V) : ℕ :=
  Set.ncard {c : F.ConnectedComponent | Odd c.supp.ncard}

/-- Cyclic successor in `Fin k` (no `NeZero` instance needed). -/
def finSucc {k : ℕ} (r : Fin k) : Fin k :=
  ⟨(r.val + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩

/-- Cyclic predecessor in `Fin k` (no `NeZero` instance needed). -/
def finPred {k : ℕ} (r : Fin k) : Fin k :=
  ⟨(r.val + k - 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩

/-- A simple odd cycle of length `k` (`Odd k`, `3 ≤ k`) in `F`, represented as an injective
cyclic `k`-tuple `f : Fin k → V`. -/
def IsOddCycleMap (F : SimpleGraph V) (k : ℕ) (f : Fin k → V) : Prop :=
  Odd k ∧ 3 ≤ k ∧ Function.Injective f ∧ ∀ r : Fin k, F.Adj (f r) (f (finSucc r))

/-- The odd girth `h(F) ∈ {3, 5, ...} ∪ {∞}` of `F`: minimum length of a simple odd cycle in `F`,
or `⊤` if `F` is bipartite. -/
noncomputable def oddGirth (F : SimpleGraph V) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ (k : ℕ) (f : Fin k → V), n = (k : ℕ∞) ∧ IsOddCycleMap F k f}

/-- A matching in `F` is a finite set of pairwise disjoint edges of `F`. -/
def IsGraphMatching (F : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ F.edgeSet) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, v ∈ e₁ → v ∉ e₂)

/-- Vertex `v` is saturated (covered) by matching `M`. -/
def matchingSaturates (M : Finset (Sym2 V)) (v : V) : Prop :=
  ∃ e ∈ M, v ∈ e

/-- A matching in `F` is perfect if it saturates every vertex. By convention, the empty graph
has a perfect matching (`M = ∅`). -/
def IsPerfectGraphMatching (F : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  IsGraphMatching F M ∧ ∀ v : V, matchingSaturates M v

/-- Existence of a perfect matching in `F`. -/
def HasPerfectMatching (F : SimpleGraph V) : Prop :=
  ∃ M : Finset (Sym2 V), IsPerfectGraphMatching F M

/-- A matching `M` of `F` is maximum if no matching of `F` has strictly more edges. -/
def IsMaximumMatching (F : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  IsGraphMatching F M ∧ ∀ M' : Finset (Sym2 V), IsGraphMatching F M' → M'.card ≤ M.card

/-- An edge `uv` of `F` is allowed if it belongs to some perfect matching of `F`. -/
def IsAllowedEdge (F : SimpleGraph V) (u v : V) : Prop :=
  ∃ M : Finset (Sym2 V), IsPerfectGraphMatching F M ∧ s(u, v) ∈ M

/-- The subgraph of allowed edges of `F`. -/
def allowedSubgraph (F : SimpleGraph V) : SimpleGraph V where
  Adj u v := IsAllowedEdge F u v
  symm := ⟨fun _ _ ⟨M, hM, he⟩ => ⟨M, hM, by simpa [Sym2.eq_swap] using he⟩⟩
  loopless := ⟨fun u ⟨M, hM, he⟩ => F.loopless.irrefl u (hM.1.1 s(u, u) he)⟩

/-- Gallai–Edmonds exposable set `E`: vertices left unmatched by at least one maximum matching. -/
def geExposable (F : SimpleGraph V) : Set V :=
  {v : V | ∃ M : Finset (Sym2 V), IsMaximumMatching F M ∧ ¬ matchingSaturates M v}

/-- Gallai–Edmonds barrier set `A`: vertices outside `E` having a neighbor in `E`. -/
def geNeighbors (F : SimpleGraph V) : Set V :=
  {a : V | a ∉ geExposable F ∧ ∃ e ∈ geExposable F, F.Adj a e}

/-- Gallai–Edmonds perfect remainder `R = V \ (E ∪ A)`. -/
def geRemainder (F : SimpleGraph V) : Set V :=
  {r : V | r ∉ geExposable F ∧ r ∉ geNeighbors F}

end GraphMatchingDefs

section IntegratedDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Inactive labels `I_A(t) = {i ∈ A : t - q illuminates i for some q ∈ Q}` at `t`. -/
noncomputable def inactiveSet (K : Set E) (Q A : Finset E) (t : E) : Finset E :=
  A.filter (fun i => ∃ q ∈ Q, Illuminates K (t - q) i)

/-- Active labels `W_A(t) = A \ I_A(t)` at `t`. -/
noncomputable def activeSet (K : Set E) (Q A : Finset E) (t : E) : Finset E :=
  A \ inactiveSet K Q A t

/-- Connected component vertex sets (as subsets of `E`) of a graph on `S : Finset E`. -/
def compVertexSets {S : Finset E} (F : SimpleGraph S) : Set (Finset E) :=
  {J : Finset E | ∃ c : F.ConnectedComponent, ∀ x : E, x ∈ J ↔ ∃ hx : x ∈ S, (⟨x, hx⟩ : S) ∈ c.supp}

/-- Slot eligibility for an inactive label `y ∈ I_A(t)` and an odd component `J` of `H[W_A(t)]`.
`slot.2 = false` is the end slot; `slot.2 = true` is the start slot. -/
def SlotEligible (K : Set E) (Q A : Finset E) (t : E) (J : Finset E) (slot : E × Bool) : Prop :=
  slot.1 ∈ inactiveSet K Q A t ∧
    if slot.2 then
      ∃ q ∈ Q, t + slot.1 - q ∈ interior K ∧
        ∃ w ∈ J, AreCompatible K slot.1 w ∧ (∀ q' ∈ Q, slot.1 + w - q' ∉ K) ∧
          AreCompatible K w q
    else
      ∃ w ∈ J, AreCompatible K slot.1 w ∧ (∀ q' ∈ Q, slot.1 + w - q' ∉ K)

/-- Simultaneous assignment of `h(J)` distinct eligible slots to each odd component `J ∈ comps`
of `H[W_A(t)]`, using each slot at most once. -/
def ValidSlotAssignment (K : Set E) (Q A : Finset E) (t : E)
    (comps : Finset (Finset E)) (assign : Finset E → Finset (E × Bool)) : Prop :=
  (∀ J ∈ comps,
    J ∈ compVertexSets (unblockedGraph K Q (activeSet K Q A t)) ∧
    Odd J.card ∧
    oddGirth (unblockedGraph K Q J) < ⊤ ∧
    ((assign J).card : ℕ∞) = oddGirth (unblockedGraph K Q J) ∧
    ∀ s ∈ assign J, SlotEligible K Q A t J s) ∧
  (∀ J₁ ∈ comps, ∀ J₂ ∈ comps, J₁ ≠ J₂ → Disjoint (assign J₁) (assign J₂))

/-- The slot penalty `r(t)`: maximum number of odd components of `H[W_A(t)]` simultaneously
assigned `h(J)` distinct eligible slots apiece (`0` if none). -/
noncomputable def slotPenalty (K : Set E) (Q A : Finset E) (t : E) : ℕ :=
  sSup {k : ℕ | ∃ (comps : Finset (Finset E)) (assign : Finset E → Finset (E × Bool)),
    ValidSlotAssignment K Q A t comps assign ∧ comps.card = k}

/-- `β(Q, A)`: number of contacts `q ∈ Q` admitting a supported pair `yz` in `A` such that one
of `y, z` has an `H`-neighbor in `A \ {y, z}` compatible with `q`. -/
noncomputable def betaCount (K : Set E) (Q A : Finset E) : ℕ :=
  (Q.filter (fun q =>
    ∃ y ∈ A, ∃ z ∈ A, IsSupportedPair K q y z ∧
      ∃ w ∈ A, w ≠ y ∧ w ≠ z ∧ AreCompatible K w q ∧
        ((AreCompatible K y w ∧ ∀ q' ∈ Q, y + w - q' ∉ K) ∨
         (AreCompatible K z w ∧ ∀ q' ∈ Q, z + w - q' ∉ K)))).card

end IntegratedDefs

section ComponentCriteriaDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gallai–Edmonds sets lifted back to `Finset E` for `compatGraph K C`. -/
noncomputable def geExposableFinset (K : Set E) (C : Finset E) : Finset E :=
  C.filter (fun x => ∃ hx : x ∈ C, (⟨x, hx⟩ : C) ∈ geExposable (compatGraph K C))

noncomputable def geNeighborsFinset (K : Set E) (C : Finset E) : Finset E :=
  C.filter (fun x => ∃ hx : x ∈ C, (⟨x, hx⟩ : C) ∈ geNeighbors (compatGraph K C))

noncomputable def geRemainderFinset (K : Set E) (C : Finset E) : Finset E :=
  C.filter (fun x => ∃ hx : x ∈ C, (⟨x, hx⟩ : C) ∈ geRemainder (compatGraph K C))

/-- Non-domination hypothesis of Lemma 2.4 on `C` within `Z`: for every `i ∈ C` and every
`a ∈ Z \ {i}`, some illuminating direction for `a` fails to illuminate `i`. -/
def NonDomination (K : Set E) (Z C : Finset E) : Prop :=
  ∀ i ∈ C, ∀ a ∈ Z, a ≠ i → ∃ v : E, Illuminates K v a ∧ ¬ Illuminates K v i

/-- Active outputs `A_J(F) = {t + i : t ∈ F, i ∈ J ∩ W_C(t)}` for single contact `q`. -/
noncomputable def activeOutputs (K : Set E) (C : Finset E) (q : E) (J F : Finset E) : Finset E :=
  ((F ×ˢ J).filter (fun p => p.2 ∈ activeSet K {q} C p.1)).image (fun p => p.1 + p.2)

/-- Exclusive inactive outputs `E_J(F) = {t + i : t ∈ F ∩ Ω, i ∈ J \ W_C(t), t + i ∉ U + (Z \ {i})}`
for single contact `q` and `Z = C ∪ {q}`. -/
noncomputable def exclusiveInactiveOutputs (K : Set E) (C : Finset E) (q : E)
    (J F : Finset E) (Ω : Set E) : Finset E :=
  ((F ×ˢ J).filter (fun p =>
    p.1 ∈ Ω ∧
    p.2 ∉ activeSet K {q} C p.1 ∧
    p.1 + p.2 ∉ interior K + (((insert q C).erase p.2 : Finset E) : Set E))).image
    (fun p => p.1 + p.2)

/-- Weak component bound on `J`: `|A_J(F)| ≥ (|J| / 2) * |F|` for every finite `F ⊆ interior K`. -/
def WeakComponentBound (K : Set E) (C : Finset E) (q : E) (J : Finset E) : Prop :=
  ∀ F : Finset E, (F : Set E) ⊆ interior K →
    ((J.card : ℝ) / 2) * (F.card : ℝ) ≤ ((activeOutputs K C q J F).card : ℝ)

/-- Strict component bound on `J`: `WeakComponentBound` plus uniform positive gain on an open
patch `Ω ⊆ interior K` under convex position, compatibility, and non-domination. -/
def StrictComponentBound (K : Set E) (C : Finset E) (q : E) (J : Finset E) : Prop :=
  WeakComponentBound K C q J ∧
  (InConvexPosition (insert q C) →
   (∃ i ∈ insert q C, ∃ j ∈ insert q C, AreCompatible K i j) →
   NonDomination K (insert q C) C →
   ∃ Ω : Set E, IsOpen Ω ∧ Ω ⊆ interior K ∧ Ω.Nonempty ∧
     ∃ cJ : ℝ, 0 < cJ ∧
       ∀ F : Finset E, (F : Set E) ⊆ interior K →
         ((J.card : ℝ) / 2) * (F.card : ℝ) + cJ * ((F.filter (fun t => t ∈ Ω)).card : ℝ) ≤
           ((activeOutputs K C q J F ∪ exclusiveInactiveOutputs K C q J F Ω).card : ℝ))

/-- Case (2) setting for a connected component `J` of `H[R]` in Theorem 1.4. -/
def IsCase2Component (K : Set E) (C : Finset E) (q : E) (J : Finset E) : Prop :=
  let R := geRemainderFinset K C
  (C : Set E) ⊆ frontier K ∧
  q ∈ frontier K ∧
  q ∉ C ∧
  IsTriangleFree (compatGraph K C) ∧
  (∀ v ∈ geExposableFinset K C, ¬ AreCompatible K q v) ∧
  minLights K ((insert q C : Finset E) : Set E) ≠ minLights K (C : Set E) ∧
  HasPerfectMatching (unblockedGraph K {q} R) ∧
  J ∈ compVertexSets (unblockedGraph K {q} R)

/-- Allowed-edge vertex cover set `B_0(y)` of Theorem 1.5 for `y ∈ J` in `L_J`. -/
def allowedCoverSet (K : Set E) (q : E) (J : Finset E) (y : J) : Set J :=
  let L := supportedUnblockedGraph K q J
  {z : J | z = y ∨
    ((allowedSubgraph L).Reachable y z ∧
      ¬ HasPerfectMatching (L.induce {w : J | w ≠ y ∧ w ≠ z}))}

/-- Criterion of Theorem 1.5 (Allowed-edge vertex cover). -/
def SatisfiesVcoverCriterion (K : Set E) (q : E) (J : Finset E) : Prop :=
  ∃ y : J, ∀ u v : J, IsSupportedPair K q u.1 v.1 →
    u ∈ allowedCoverSet K q J y ∨ v ∈ allowedCoverSet K q J y

/-- Edge `r` of an odd cycle `f : Fin k → J` is kept and `X`-free under Theorem 1.6(3). -/
def sparseKeptCycleEdge {J : Finset E} (B X : Finset J) {k : ℕ} (f : Fin k → J) (r : Fin k) :
    Prop :=
  let r1 := finSucc r
  let r2 := finSucc r1
  let rm1 := finPred r
  f r ∉ X ∧ f r1 ∉ X ∧
  ¬ (f r ∈ B ∧ f r1 ∉ B ∧ f r2 ∉ B) ∧
  ¬ (f r1 ∈ B ∧ f r ∉ B ∧ f rm1 ∉ B)

/-- Sparse variable matching barrier data `(B, X)` with `J_0 = L_J` (`useLJ = true`) or
`J_0 = H[J]` (`useLJ = false`) in Theorem 1.6. -/
def IsSparseBarrier (K : Set E) (q : E) (J : Finset E) (useLJ : Bool) (B X : Finset J) : Prop :=
  let H := unblockedGraph K {q} J
  let J0 := if useLJ then supportedUnblockedGraph K q J else H
  Disjoint B X ∧
  (∀ u v : J, IsSupportedPair K q u.1 v.1 →
    ∃ XD : Finset J, XD ⊆ X ∧
      let SD := B ∪ {u, v} ∪ XD
      SD.card ≤ oddComponentsCount (J0.induce {w : J | w ∉ SD})) ∧
  (∀ (k : ℕ) (f : Fin k → J), IsOddCycleMap H k f → (∀ r, f r ∉ B) →
    5 ≤ (Finset.univ.filter (fun r : Fin k => f r ∉ X ∧ f (finSucc r) ∉ X)).card) ∧
  (∀ (k : ℕ) (f : Fin k → J), IsOddCycleMap H k f → (∃ r, f r ∈ B) →
    3 ≤ (Finset.univ.filter (fun r : Fin k => sparseKeptCycleEdge B X f r)).card)

/-- Weak criterion of Theorem 1.6 (Sparse variable barriers). -/
def SatisfiesSparseWeakCriterion (K : Set E) (q : E) (J : Finset E) : Prop :=
  ∃ (useLJ : Bool) (B X : Finset J), IsSparseBarrier K q J useLJ B X

/-- Strict-capable criterion of Theorem 1.6: either `J_0 = L_J` or `B ∪ X ≠ ∅`. -/
def SatisfiesSparseStrictCriterion (K : Set E) (q : E) (J : Finset E) : Prop :=
  ∃ (useLJ : Bool) (B X : Finset J),
    IsSparseBarrier K q J useLJ B X ∧ (useLJ = true ∨ (B ∪ X).Nonempty)

/-- Side partition data `(X_1, ..., X_k)` with distinguished subsets `S_X ⊆ X` in Theorem 5.1. -/
def IsSidePartition (K : Set E) (q : E) (J : Finset E) (k : ℕ)
    (part dist : Fin k → Finset J) : Prop :=
  let H := unblockedGraph K {q} J
  1 ≤ k ∧
  (∀ r, (part r).Nonempty) ∧
  (∀ r s, r ≠ s → Disjoint (part r) (part s)) ∧
  (Finset.univ.biUnion part = Finset.univ) ∧
  (∀ r, dist r ⊆ part r) ∧
  (∀ r s, r ≠ s → ∀ u ∈ part r, ∀ v ∈ part s, H.Adj u v → u ∈ dist r ∧ v ∈ dist s) ∧
  (∀ u v : J, IsSupportedPair K q u.1 v.1 → ∃ r, u ∈ dist r ∧ v ∈ dist r) ∧
  (∀ r,
    let loc := H.induce {w : J | w ∈ part r \ dist r}
    if Odd (part r).card then oddComponentsCount loc + 1 = (dist r).card
    else oddComponentsCount loc = (dist r).card)

/-- Criterion of Theorem 5.1 (Side partitions). -/
def SatisfiesSidesCriterion (K : Set E) (q : E) (J : Finset E) : Prop :=
  ∃ (k : ℕ) (part dist : Fin k → Finset J), IsSidePartition K q J k part dist

/-- Combined weak criterion in Theorem 1.4(2). -/
def SatisfiesWeakCriterion (K : Set E) (q : E) (J : Finset E) : Prop :=
  SatisfiesVcoverCriterion K q J ∨
  SatisfiesSparseWeakCriterion K q J ∨
  SatisfiesSidesCriterion K q J

/-- Combined strict-capable criterion in Theorem 1.4(2). -/
def SatisfiesStrictCriterion (K : Set E) (q : E) (J : Finset E) : Prop :=
  SatisfiesVcoverCriterion K q J ∨
  SatisfiesSparseStrictCriterion K q J ∨
  SatisfiesSidesCriterion K q J

end ComponentCriteriaDefs

end HadwigerCommonVertex

open Finset HadwigerCommonVertex

namespace HadwigerCommonVertex.Registry

/-- **Theorem 1.1 (`\label{thm:polytopes}`).** -/
theorem theorem_1_1 {d : ℕ} (hd : 1 ≤ d) {P : Set (Fin d → ℝ)}
    (hP : IsConvexBody P) (hPoly : IsPolytope P)
    {q : Fin d → ℝ} (hq : q ∈ P.extremePoints ℝ) :
    (NoLitTriple P (P.extremePoints ℝ \ {q}) → illuminationNumber P ≤ 2 ^ d) ∧
    (∀ y ∈ P.extremePoints ℝ, y ≠ q →
      (∀ a ∈ P.extremePoints ℝ, ∀ b ∈ P.extremePoints ℝ, ∀ c ∈ P.extremePoints ℝ,
        AreCompatible P a b → AreCompatible P b c → AreCompatible P a c →
          (q = a ∨ q = b ∨ q = c) ∧ (y = a ∨ y = b ∨ y = c)) →
      illuminationNumber P ≤ 2 ^ d ∧
        (illuminationNumber P = 2 ^ d ↔ IsParallelotope P)) := by
  sorry

/-- **Theorem 1.2 (`\label{thm:integrated}`).** -/
theorem theorem_1_2 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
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
  sorry

/-- **Corollary 1.3 (`\label{cor:trifree}`).** -/
theorem corollary_1_3 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C : Finset (Fin d → ℝ)}
    (hC : (C : Set (Fin d → ℝ)) ⊆ frontier K)
    (hTF : IsTriangleFree (compatGraph K C))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hμ : μ (interior K) = 1) :
    (minLights K (C : Set (Fin d → ℝ)) : ℝ) ≤ translateEnvelope μ (C : Set (Fin d → ℝ)) ∧
    (StrictnessHypotheses K C μ →
      (minLights K (C : Set (Fin d → ℝ)) : ℝ) < translateEnvelope μ (C : Set (Fin d → ℝ))) := by
  sorry

/-- **Theorem 1.5 (`\label{thm:vcover}`).** -/
theorem theorem_1_5 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hCase2 : IsCase2Component K C q J) :
    (SatisfiesVcoverCriterion K q J → StrictComponentBound K C q J) ∧
    ((∃ y ∈ J, ∀ u ∈ J, ∀ v ∈ J, IsSupportedPair K q u v → u = y ∨ v = y) →
      SatisfiesVcoverCriterion K q J ∧ StrictComponentBound K C q J) := by
  sorry

/-- **Theorem 1.6 (`\label{thm:sparse}`).** -/
theorem theorem_1_6 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {C J : Finset (Fin d → ℝ)} {q : Fin d → ℝ}
    (hCase2 : IsCase2Component K C q J)
    {useLJ : Bool} {B X : Finset J}
    (hSparse : IsSparseBarrier K q J useLJ B X) :
    WeakComponentBound K C q J ∧
    ((useLJ = true ∨ (B ∪ X).Nonempty) → StrictComponentBound K C q J) := by
  sorry

end HadwigerCommonVertex.Registry
