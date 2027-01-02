module

import ComplexGeometry.Surface.Elliptic.Equality.SimplePrimitiveEquality
import ComplexGeometry.Surface.Elliptic.Equality.PrimitiveEllipticGenus
import ComplexGeometry.Divisor.Reduced.ReducedMultiplicity
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound

/-!
# Smooth elliptic fiber supports when the holomorphic Euler characteristic vanishes
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p) (hχ : structureEulerChar E X = 0)

include f hm hχ

theorem isSmoothHypersurface_of_euler_eq_zero (b : B) :
    IsSmoothHypersurface ℂ E (p ⁻¹' {b}) := by
  obtain ⟨h₁,h₂,h₃⟩ := f.base_properties
  obtain ⟨e,-⟩ := f.regular_genus
  exact (f.isDefiningSection_of_euler_eq_zero hm hχ b).isSmoothHypersurface e

theorem regularLocus_of_euler_eq_zero (b : B) :
    hypersurfaceRegularLocus E (p ⁻¹' {b}) = p ⁻¹' {b} := by
  obtain ⟨e,-⟩ := f.regular_genus
  exact Set.Subset.antisymm (fun _ hx ↦ hx.1) (fun x hx ↦
    ((f.isSmoothHypersurface_of_euler_eq_zero hm hχ b).slice x hx).mem_hypersurfaceRegularLocus e hx)

theorem exists_genus_one_atlas_of_euler_eq_zero (b : B) :
    ∃ a : EmbeddedAtlas ℂ E (p ⁻¹' {b}), a.genus = 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := f.base_properties
  exact f.exists_genus_one_atlas b (f.isDefiningSection_of_euler_eq_zero hm hχ b)

end ComplexGeometry.IsEllipticFibration
