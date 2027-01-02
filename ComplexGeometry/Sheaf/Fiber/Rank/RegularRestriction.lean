module

import ComplexGeometry.Sheaf.Period.Rational.RationalRestriction
import ComplexGeometry.Fibration.LocalProduct.RegularFiberContractible
import ComplexGeometry.Fibration.Tube.Comparison.TubeCycle
public import ANNS.ChapterII.CechBaseSingular
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# The comparison on a regular fiber transfers bijective restriction in any degree
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E D : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p) (hpr : IsProperMap p) [SecondCountableTopology X]
  {U : Opens B} (a : U)
  (hn : ∃ x, p x = a.val)
  (ha : ∀ x, p x = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

include hpr hn ha in
theorem bijective_pullConstant_regular_tube_of_rationalPullback {n : ℕ}
    (h : Bijective (RationalCohomology.pullback
      (inclusionInTube (⟨p, hp.continuous⟩ : C(X, B)) a) n)) :
    Bijective (BaseMap.pullConstant (TopCat.ofHom (inclusionInTube
      (⟨p, hp.continuous⟩ : C(X, B)) a)) ℚ n) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let : StronglyLocallyContractibleSpace X := stronglyLocallyContractible_of_real_model E X
  let : ParacompactSpace (fiberTube hp.continuous U) := DirectImage.paracompact_open _
  let : CompactSpace ↥(p ⁻¹' {a.val}) :=
    isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
  let : ParacompactSpace ↥(p ⁻¹' {a.val}) := inferInstance
  exact bijective_pullConstant_of_rationalPullback (X := fiberTube hp.continuous U)
    (Y := ↥(p ⁻¹' {a.val})) (DirectImage.locallyContractible_open _)
    (locallyContractible_regularFiber hp a.val hn ha)
    (inclusionInTube (⟨p, hp.continuous⟩ : C(X, B)) a) h

end ComplexGeometry
