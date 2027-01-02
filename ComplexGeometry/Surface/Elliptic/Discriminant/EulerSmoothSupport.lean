module

import ComplexGeometry.Surface.Elliptic.Discriminant.SmoothSupportDiscriminant
import ComplexGeometry.Surface.Elliptic.Equality.SmoothFiberEquality
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
import ComplexGeometry.Divisor.Reduced.ReducedMultiplicity
import ComplexGeometry.Surface.Elliptic.Discriminant.DiscriminantDegree
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound
import ComplexGeometry.Surface.Elliptic.Equality.SimplePrimitiveEquality

/-!
# The equality case of the holomorphic Euler characteristic bound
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
  (hm : IsRelativelyMinimal E p)

include f hm

/-- Equality is detected by smoothness of the supports. No restriction on the
common multiplicities of the fibers enters this criterion. -/
theorem euler_eq_zero_iff_regularLocus :
    structureEulerChar E X = 0 ↔
      ∀ b, hypersurfaceRegularLocus E (p ⁻¹' {b}) = p ⁻¹' {b} := by
  refine ⟨f.regularLocus_of_euler_eq_zero hm,fun h ↦ ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := f.base_properties
  obtain ⟨D⟩ := f.nonempty_periodData hm
  exact D.euler_eq_zero_iff.mpr fun b ↦ D.discriminant_ne_zero_of_regularLocus b (h b)

theorem euler_eq_zero_iff_smooth_supports :
    structureEulerChar E X = 0 ↔ ∀ b, IsSmoothHypersurface ℂ E (p ⁻¹' {b}) := by
  refine ⟨f.isSmoothHypersurface_of_euler_eq_zero hm,fun h ↦ ?_⟩
  obtain ⟨e,-⟩ := f.regular_genus
  exact (f.euler_eq_zero_iff_regularLocus hm).mpr fun b ↦ Set.Subset.antisymm
    (fun _ hx ↦ hx.1) fun x hx ↦ ((h b).slice x hx).mem_hypersurfaceRegularLocus e hx

theorem euler_pos_iff_singular_support :
    0 < structureEulerChar E X ↔ ∃ b, ¬ IsSmoothHypersurface ℂ E (p ⁻¹' {b}) := by
  rw [lt_iff_le_and_ne, and_iff_right (f.structureEulerChar_nonneg hm), ne_comm,
    Ne, f.euler_eq_zero_iff_smooth_supports hm,not_forall]

theorem euler_eq_zero_iff_primitiveFiber [CompactSpace B] [ConnectedSpace B] [Nontrivial B] :
    structureEulerChar E X = 0 ↔ ∀ b,
      IsDefiningSection (primitiveFiberSection f.holomorphic f.surjective b) (p ⁻¹' {b}) := by
  refine ⟨f.isDefiningSection_of_euler_eq_zero hm,fun h ↦ ?_⟩
  obtain ⟨e,-⟩ := f.regular_genus
  exact (f.euler_eq_zero_iff_smooth_supports hm).mpr fun b ↦ (h b).isSmoothHypersurface e

end ComplexGeometry.IsEllipticFibration
