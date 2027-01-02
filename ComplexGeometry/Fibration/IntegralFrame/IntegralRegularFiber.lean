module

import ComplexGeometry.Sheaf.Period.Integral.IntegralConstantRank
import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantFiber
public import ComplexGeometry.Topology.Betti.Basic

/-!
# First integral cohomology of a regular fiber of a proper holomorphic map
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {E D F : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B] [T2Space B]
  (e : E ≃ₗ[ℂ] F × D) {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (hpr : IsProperMap p)

include e hpr in
omit [T2Space B] in
theorem nonempty_integralFirstEquiv_of_regular
    (a : B) (hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))
    (ha : bettiNumber ↥(p ⁻¹' {a}) 1 = 2) :
    Nonempty (fiberCohomology (⟨p, hp.continuous⟩ : C(X, B)) a ℤ ≃+ (ℤ × ℤ)) := by
  let A := regularFiberAtlas e hp a hd
  let : ChartedSpace F ↥(p ⁻¹' {a}) := A.chartedSpace
  let : IsManifold 𝓘(ℂ, F) ∞ ↥(p ⁻¹' {a}) := A.isManifold
  let : CompactSpace ↥(p ⁻¹' {a}) :=
    isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
  exact nonempty_constantCohomology_int_prod_of_betti_two F ↥(p ⁻¹' {a}) ha

end ComplexGeometry
