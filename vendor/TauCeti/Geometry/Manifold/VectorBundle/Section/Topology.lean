/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorBundle/Section/Topology.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Gluing
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CLMApply
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
public import Mathlib.Topology.ContinuousMap.LocallyConvex
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The compact derivative topology on bundle sections

Fix open frame domains in a smooth vector bundle. `ContMDiffSection.frameTopology` is the
topology of uniform convergence on compact coordinate sets of every available derivative of
the frame coefficients. It is a topological vector space, locally convex over the reals.
The convergence criterion `ContMDiffSection.tendsto_frameTopology_iff` uses the existing
`Bundle.Trivialization.chartDerivativeSeminorm`, applied to differences of sections.

For a cover, the coefficient map `TauCeti.Manifold.sectionFrameCoordinates` is a closed
embedding into the product of weak Whitney coefficient spaces. Its image consists exactly
of tuples satisfying the actual bundle transition law, as proved in `Section.Gluing`.
Thus this topology retains the gluing equations when taking coefficient limits.
Point evaluation is continuous, and the section space is Hausdorff. When the source model is
locally compact, evaluation is jointly continuous in the section and base point.

A family of sections indexed by a manifold `P` which is jointly `C^n` on `P × M`, as a map into
the total space, is continuous into this topology
(`ContMDiffSection.continuous_frameTopology_of_contMDiff`): its frame coefficients form a jointly
`C^n` family of vector-valued maps on each frame domain, and such families are continuous for the
weak Whitney topology (`ContMDiff.continuous_manifoldWeakWhitney`). This is how the sections built
by smooth constructions with parameters, such as cutoff interpolations, become continuous paths and
homotopies of sections.

The topology is supplied explicitly, rather than installed globally, since the frame domains
are parameters. The results here concern a specified family of frame domains. Cover comparison
and continuity of open restriction are proved in `Section.FrameCover`; completeness is separate.
Neither compactness nor finite dimensionality is needed, and chart derivatives allow corners.

## References

* M. Hirsch, *Differential Topology*, GTM 33, Chapter 2, §1, for compact derivative topologies.

The construction uses the native chart jets and frame coordinates, and the closed-image
gluing theorem `TauCeti.Manifold.isClosed_range_sectionFrameCoordinates`.
-/

public section

noncomputable section

open Bundle Set Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace ContMDiffSection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F V I] [IsManifold I n M]
  {ι : Type*} (e : ι → Trivialization F (π F V))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- All source-chart derivatives of the local frame coefficients, as a linear map into
the product of compact-open continuous-map spaces. -/
-- Use the simp normal form of the target so `frameJet_apply` can rewrite this dependent coercion.
def frameJet : Cₛ^n⟮I; F, V⟯ →ₗ[𝕜]
    ∀ (i : ι) (x : U i) (m : {m : ℕ // m ≤ n}),
      C(↥(I.target ∩ I.symm ⁻¹' (chartAt H x).target), E [×(m : ℕ)]→L[𝕜] F) :=
  LinearMap.pi fun i ↦ LinearMap.pi fun x ↦ LinearMap.pi fun m ↦
    (ContMDiffMap.chartIteratedFDerivLinearMap x m m.property).comp
      ((e i).frameCoordinates (hU i))

/-- The frame jet is the native chart derivative of the frame-coordinate function. -/
-- Normalize the dependent coercion's chart target, as required by simp normal form.
@[simp]
theorem frameJet_apply (s : Cₛ^n⟮I; F, V⟯) (i : ι) (x : U i)
    (m : {m : ℕ // m ≤ n}) :
    DFunLike.coe (F := Cₛ^n⟮I; F, V⟯ →ₗ[𝕜]
      ∀ (i : ι) (x : U i) (m : {m : ℕ // m ≤ n}),
        C(↥(I.target ∩ I.symm ⁻¹' (chartAt H x).target), E [×(m : ℕ)]→L[𝕜] F))
      (frameJet e U hU) s i x m =
      ContMDiffMap.chartIteratedFDeriv ((e i).frameCoordinates (hU i) s) x m m.property :=
  ContMDiffMap.chartIteratedFDerivLinearMap_apply _ _ _ _

/-- The topology of compact convergence of all available coordinate derivatives in the
specified frame domains. For smooth sections, all finite derivative orders are included. -/
@[instance_reducible]
def frameTopology : TopologicalSpace Cₛ^n⟮I; F, V⟯ :=
  .induced (frameJet (I := I) e U hU) inferInstance

/-- A section family is continuous exactly when all its frame-coordinate chart jets are
continuous in the compact-open topology. -/
theorem continuous_frameTopology_iff {P : Type*} [TopologicalSpace P]
    {s : P → Cₛ^n⟮I; F, V⟯} :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous s ↔ ∀ (i : ι) (x : U i) (m : ℕ) (hm : m ≤ n),
      Continuous (fun p ↦
        ContMDiffMap.chartIteratedFDeriv ((e i).frameCoordinates (hU i) (s p)) x m hm) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  simp only [continuous_induced_rng, continuous_pi_iff, Function.comp_def,
    frameJet_apply]
  refine forall_congr' fun i ↦ forall_congr' fun x ↦ ?_
  simp only [Subtype.forall]
  -- `extChartAt` is a simp definition. Reconcile its native chart-jet target with the
  -- expanded target required for the dependent coercion in `frameJet_apply` to be simp-normal.
  convert! Iff.rfl

/-- A chosen frame-coordinate jet depends continuously on the section. -/
theorem continuous_frameJet_apply (i : ι) (x : U i) (m : ℕ) (hm : m ≤ n) :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous (fun s : Cₛ^n⟮I; F, V⟯ ↦
      ContMDiffMap.chartIteratedFDeriv ((e i).frameCoordinates (hU i) s) x m hm) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  exact (continuous_frameTopology_iff (I := I) (n := n) e U hU).mp continuous_id i x m hm

/-- A frame-coordinate jet at a chosen coordinate point depends continuously on the section. -/
theorem continuous_frameJetAt (i : ι) (x : U i) (m : ℕ) (hm : m ≤ n)
    (z : (extChartAt I x).target) :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous ((e i).frameJetAt (hU i) x m hm z) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  rw [funext ((e i).frameJetAt_apply (hU i) x m hm z)]
  exact (continuous_eval_const z).comp (continuous_frameJet_apply e U hU i x m hm)

/-- Addition and subtraction are continuous for the frame topology. -/
theorem isTopologicalAddGroup_frameTopology :
    let _ := frameTopology (I := I) (n := n) e U hU
    IsTopologicalAddGroup Cₛ^n⟮I; F, V⟯ :=
  isTopologicalAddGroup_induced (frameJet (I := I) e U hU)

/-- The additive uniformity compatible with the existing compact derivative frame topology.
It is supplied explicitly because the frame system is a parameter. -/
@[expose, instance_reducible]
def frameUniformSpace : UniformSpace Cₛ^n⟮I; F, V⟯ :=
  let _ := frameTopology (I := I) (n := n) e U hU
  let _ := isTopologicalAddGroup_frameTopology (I := I) (n := n) e U hU
  IsTopologicalAddGroup.rightUniformSpace _

/-- The frame uniformity makes sections a uniform additive group. -/
theorem isUniformAddGroup_frameUniformSpace :
    let _ := frameUniformSpace (I := I) (n := n) e U hU
    IsUniformAddGroup Cₛ^n⟮I; F, V⟯ := by
  let _ := frameTopology (I := I) (n := n) e U hU
  let _ := isTopologicalAddGroup_frameTopology (I := I) (n := n) e U hU
  let _ := frameUniformSpace (I := I) (n := n) e U hU
  exact isUniformAddGroup_of_addCommGroup

/-- Joint scalar multiplication is continuous for the frame topology. -/
theorem continuousSMul_frameTopology :
    let _ := frameTopology (I := I) (n := n) e U hU
    ContinuousSMul 𝕜 Cₛ^n⟮I; F, V⟯ :=
  continuousSMul_induced (frameJet (I := I) e U hU)

section Coefficients

open scoped TauCeti.ManifoldWeakWhitney

/-- Frame coefficients depend continuously on the section in the weak Whitney topology. -/
theorem continuous_frameCoordinates (i : ι) :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous ((e i).frameCoordinates (I := I) (n := n) (hU i)) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  apply ContMDiffMap.continuous_manifoldWeakWhitney_iff.mpr
  intro x y m hm K hK W hW
  rw [ContMDiffMap.chartJetSet_self_target x y m hm K W]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo hK hW).preimage
    (continuous_frameJet_apply e U hU i x m hm)

/-- Continuity into the frame topology can be checked on the weak Whitney spaces of
coefficient functions. -/
theorem continuous_frameTopology_iff_frameCoordinates {P : Type*} [TopologicalSpace P]
    {s : P → Cₛ^n⟮I; F, V⟯} :
    let _ := frameTopology (I := I) (n := n) e U hU
    Continuous s ↔ ∀ i, Continuous (fun p ↦ (e i).frameCoordinates (hU i) (s p)) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  constructor
  · intro hs i
    exact (continuous_frameCoordinates e U hU i).comp hs
  · intro hs
    apply (continuous_frameTopology_iff e U hU).mpr
    intro i x m hm
    exact (ContMDiffMap.continuous_chartIteratedFDeriv x m hm).comp (hs i)

/-- A section map is continuous for the frame topologies if, on each common frame domain, its
coordinates are a fixed smooth family of continuous linear maps applied to the source
coordinates. The family may depend on the frame index and on the base point, but not on the
section. No covering assumption on the frame domains is required. -/
theorem continuous_frameTopology_of_frameCoordinates_eq_clmApplyLinearMap
    {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
    [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle 𝕜 G W] [ContMDiffVectorBundle n G W I]
    (e' : ι → Trivialization G (π G W)) [∀ i, MemTrivializationAtlas (e' i)]
    (hU' : ∀ i, (U i : Set M) ⊆ (e' i).baseSet)
    {f : Cₛ^n⟮I; F, V⟯ → Cₛ^n⟮I; G, W⟯} (A : ∀ i, C^n⟮I, U i; 𝓘(𝕜, F →L[𝕜] G), F →L[𝕜] G⟯)
    (hf : ∀ i s, (e' i).frameCoordinates (hU' i) (f s) =
      ContMDiffMap.clmApplyLinearMap (A i) ((e i).frameCoordinates (hU i) s)) :
    let _ := frameTopology (I := I) (n := n) e U hU
    let _ := frameTopology (I := I) (n := n) e' U hU'
    Continuous f := by
  let _ := frameTopology (I := I) (n := n) e U hU
  let _ := frameTopology (I := I) (n := n) e' U hU'
  apply (continuous_frameTopology_iff_frameCoordinates e' U hU').mpr
  intro i
  exact ((ContMDiffMap.continuous_clmApplyLinearMap (A i)).comp
    (continuous_frameCoordinates e U hU i)).congr fun s ↦ (hf i s).symm

/-- The topology on sections is induced by their tuple of weak Whitney frame coefficients,
as well as by their coordinate jets. -/
theorem isInducing_sectionFrameCoordinates :
    let _ := frameTopology (I := I) (n := n) e U hU
    IsInducing (TauCeti.Manifold.sectionFrameCoordinates (I := I) (n := n) e U hU) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  let J : (∀ i, C^n⟮I, U i; 𝓘(𝕜, F), F⟯) →
      ∀ (i : ι) (x : U i) (m : {m : ℕ // m ≤ n}),
        C((extChartAt I x).target, E [×(m : ℕ)]→L[𝕜] F) :=
    fun f i x m ↦ ContMDiffMap.chartIteratedFDeriv (f i) x m m.property
  have hJ : Continuous J := continuous_pi fun i ↦ continuous_pi fun x ↦
    continuous_pi fun m ↦
      (ContMDiffMap.continuous_chartIteratedFDeriv x m m.property).comp (continuous_apply i)
  have hcomp : J ∘ TauCeti.Manifold.sectionFrameCoordinates (I := I) e U hU =
      frameJet e U hU := by
    funext s i x m
    dsimp only [Function.comp_apply, J]
    rw [frameJet_apply]
    -- The exported coefficient maps agree pointwise by their evaluation lemmas;
    -- neither map's definition needs to be unfolded.
    congr 1
    ext y
    simp
  have hc : Continuous (TauCeti.Manifold.sectionFrameCoordinates (I := I) (n := n) e U hU) := by
    apply continuous_pi
    intro i
    refine (continuous_frameCoordinates e U hU i).congr fun s ↦ ?_
    ext y
    simp
  apply IsInducing.of_comp hc hJ
  rw [hcomp]
  exact .induced _

/-- For a frame cover, sections form a closed subspace of the product of weak Whitney
coefficient spaces. The image is characterized by the bundle transition equations in
`TauCeti.Manifold.mem_range_sectionFrameCoordinates_iff`. -/
theorem isClosedEmbedding_sectionFrameCoordinates (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology (I := I) (n := n) e U hU
    IsClosedEmbedding (TauCeti.Manifold.sectionFrameCoordinates (I := I) (n := n) e U hU) := by
  let _ := frameTopology (I := I) (n := n) e U hU
  exact ⟨⟨isInducing_sectionFrameCoordinates e U hU,
    TauCeti.Manifold.sectionFrameCoordinates_injective e U hU hcover⟩,
    TauCeti.Manifold.isClosed_range_sectionFrameCoordinates e U hU hcover⟩

/-- A frame cover gives a Hausdorff topology on sections. -/
theorem t2Space_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i) :
    let _ := frameTopology (I := I) (n := n) e U hU
    T2Space Cₛ^n⟮I; F, V⟯ := by
  let _ := frameTopology (I := I) (n := n) e U hU
  exact (isClosedEmbedding_sectionFrameCoordinates (I := I) (n := n)
    e U hU hcover).isEmbedding.t2Space

section Evaluation

variable [LocallyCompactSpace E]

end Evaluation

section Family

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold I' n P]

end Family

end Coefficients

end ContMDiffSection

namespace ContMDiffSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} [ContMDiffVectorBundle n F V I] [IsManifold I n M]
  {ι : Type*} (e : ι → Trivialization F (π F V))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- The compact derivative topology on real bundle sections is locally convex. -/
theorem locallyConvexSpace_frameTopology :
    let _ := frameTopology (I := I) (n := n) e U hU
    LocallyConvexSpace ℝ Cₛ^n⟮I; F, V⟯ :=
  .induced (frameJet (I := I) (n := n) e U hU)

end ContMDiffSection
