module

import ComplexGeometry.Surface.Elliptic.LocalProduct.GenusOneBundle
import ComplexGeometry.Surface.Elliptic.KodairaDimension.PositiveGenus
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound
import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberEquality

/-!
# The nonpositive Kodaira case over a curve of positive genus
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
  (hm : IsRelativelyMinimal E p) (hg : 0 < curveGenus B)

include f hm hg

theorem genus_one_and_submersion_of_ne_one (hk : kodairaDimension E X ≠ 1) :
    curveGenus B = 1 ∧ ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) := by
  obtain ⟨h₁,h₂,h₃⟩ := f.base_properties
  obtain ⟨e,c,hd,hc,hg'⟩ := f.exists_regularFiber
  have he := f.structureEulerChar_nonneg hm
  rw [Ne,kodairaDimension_eq_one_iff_elliptic_of_pos_genus f.holomorphic e c hd hc hg'
    hm f.surjective hg he,not_or,not_or] at hk
  obtain ⟨hgb,hχ,hno⟩ := hk
  refine ⟨by omega,f.submersion_of_euler_eq_zero hm (by omega) (fun b ↦ ?_)⟩
  have h := fiberMultiplicity_pos f.holomorphic f.surjective b
  have hn : ¬ 1 < fiberMultiplicity f.holomorphic f.surjective b := fun h' ↦ hno ⟨b,h'⟩
  omega

theorem hasEllipticBundle_of_ne_one (hk : kodairaDimension E X ≠ 1) :
    HasEllipticBundle E X := by
  obtain ⟨h,h'⟩ := f.genus_one_and_submersion_of_ne_one hm hg hk
  exact f.hasEllipticBundle_of_genus_one hm h h'

end ComplexGeometry.IsEllipticFibration
