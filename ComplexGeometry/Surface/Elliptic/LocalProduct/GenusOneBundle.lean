module

import ComplexGeometry.Curve.Uniformization.GenusOneUniformization
import ComplexGeometry.Surface.Elliptic.LocalProduct.ProductBundle
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound

/-!
# Recognizing an elliptic bundle over a genus one base
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p)

include f hm

theorem hasEllipticBundle_of_genus_one
    (hg : curveGenus B = 1) (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    HasEllipticBundle E X := by
  obtain ⟨h₁,h₂,h₃⟩ := f.base_properties
  obtain ⟨L,hL,hl,⟨e⟩⟩ := isComplexTorus_iff_curveGenus_eq_one.mpr hg
  obtain ⟨M,hM,hm',h⟩ := f.exists_ellipticBundle_comp_of_submersion hm
    e.symm.isLocalDiffeomorph e.symm.injective e.symm.surjective hd
  exact ⟨L,M,hL,hM,hl,hm',e.symm ∘ p,h⟩

end ComplexGeometry.IsEllipticFibration
