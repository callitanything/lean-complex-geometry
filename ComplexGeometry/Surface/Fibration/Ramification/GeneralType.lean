module

import ComplexGeometry.Surface.Fibration.Ramification.EulerTest
import ComplexGeometry.Surface.Fibration.Divisor.GeneralTypeGenus
import ComplexGeometry.Surface.MinimalModel.CanonicalDegrees
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Surface.Classification.GeneralType
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Fibration.Canonical.CanonicalEffectivity
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.Surface.Intersection.Pairing.WeightedTensor

/-!
# The fibration estimate in general type
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p)
  [T2Space X] [CompactSpace B] [ConnectedSpace B]
  (hm : IsMinimalSurface E X) (h : IsSurfaceOfGeneralType E X)

include hp hs h in
/-- In general type every full fiber has arithmetic genus at least
two. A genus-one base gives an equality test with no genus input. -/
theorem IsMinimalSurface.exists_generalType_fibration_test (hg : 0 < curveGenus B) :
    ∃ (ι : Type) (L : LineCocycle E X ι) (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y),
      (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧
      4 * (curveGenus B : ℤ) - 4 ≤ L.intersectionNumber hm.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) ∧
      ((∀ b, IsConnected (p ⁻¹' {b})) → curveGenus B = 1 →
        ((L.intersectionNumber hm.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) = 0 ∧ ∀ x, V x ≠ 0) ↔
          ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))) := by
  let b := Classical.choice (inferInstance : Nonempty B)
  have hG := h.two_le_arithmeticGenus_fiber hp hs b
  have hn : kodairaDimension E X ≠ ⊥ := kodairaDimension_nonneg_iff.mp (by rw [h.2]; norm_num)
  obtain ⟨ι,L,V,hV,hfin,hle,he⟩ := exists_relativeTangent_euler_test hp hs hm.dimension
    (hm.canonical_isNefOnCurves hn) b
  refine ⟨ι,L,V,hV,hfin,le_trans ?_ hle,?_⟩
  · have ht := mul_le_mul_of_nonneg_left
      (show (2 : ℤ) ≤ 2 * arithmeticGenus (fiberDivisorSection hp b) - 2 by omega)
      (show (0 : ℤ) ≤ 2 * (curveGenus B : ℤ) - 2 by omega)
    omega
  · intro hc hb
    have ht := he hc (by omega)
    rw [hb] at ht
    norm_num at ht
    exact ht.symm

end ComplexGeometry
