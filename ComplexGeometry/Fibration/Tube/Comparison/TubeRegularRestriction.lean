module

import ComplexGeometry.Fibration.Tube.Filling.TubeRestriction
import ComplexGeometry.Fibration.LocalProduct.RegularFiberContractible
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantRationalPullback
import ComplexGeometry.Fibration.Tube.Comparison.TubeCycle
public import ANNS.ChapterII.CechBaseSingular
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Restriction of constant-sheaf cohomology to a regular fiber of a disc tube
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  {U : Opens B} (e : ↥U ≃ₜ ℂ) (b : U)
  (hd : ∀ x, p x ∈ U → p x ≠ b.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (a : U) (ha : ∀ x, p x = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))

variable [ConnectedSpace M] [SecondCountableTopology M] [Nontrivial B]
  (hc : ∀ y, (∀ x, p x = y → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {y}))

include hpr hs e hd ha hc

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
theorem injective_pullConstant_regular_tube :
    Injective (BaseMap.pullConstant (TopCat.ofHom (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) ℚ 1) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let : StronglyLocallyContractibleSpace M := stronglyLocallyContractible_of_real_model E M
  let : ParacompactSpace (fiberTube hp.continuous U) := DirectImage.paracompact_open _
  let : CompactSpace ↥(p ⁻¹' {a.val}) :=
    isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
  let : ParacompactSpace ↥(p ⁻¹' {a.val}) := inferInstance
  let q : C(↥(p ⁻¹' {a.val}), fiberTube hp.continuous U) :=
    inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a
  have hq : Injective (RationalCohomology.pullback q 1) :=
    injective_rationalPullback_tube_curve hp hpr hs e b hd a ha hc
  exact injective_pullConstant_of_rationalPullback (X := fiberTube hp.continuous U)
    (Y := ↥(p ⁻¹' {a.val})) (DirectImage.locallyContractible_open _)
    (locallyContractible_regularFiber hp a.val (hs a.val) ha) q hq

end ComplexGeometry
