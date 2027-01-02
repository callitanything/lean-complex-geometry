module

import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
public import ComplexGeometry.Curve.Divisor.Section.DivisorUnit
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
public import ComplexGeometry.Surface.Fibration.Intersection.ComponentMatrix
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveDivisor
import ComplexGeometry.Surface.Divisor.Connected.NumericallyConnectedUnit
import ComplexGeometry.Surface.Fibration.Intersection.ComponentKernel
import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveConnected

/-!
# The intersection matrix and primitive divisor of a connected compact fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle Matrix

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T1Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections} (A : LineCocycle ℂ B κ)

namespace LineCocycle.IsCompactDivisor

variable [T2Space X] (d : finrank ℂ E = 2)
  (D : IsCompactDivisor (fiberDivisorSection hp b))
  [Fintype ↥(divisorComponents (fiberDivisorSection hp b))]
  (hc : IsConnected (p ⁻¹' {b}))

omit [T1Space B] in
theorem fiber_nonpos (x : ↥(divisorComponents (fiberDivisorSection hp b)) → ℤ) :
    x ⬝ᵥ D.componentMatrix d *ᵥ x ≤ 0 :=
  D.componentMatrix_nonpos d (D.component_degree_fiber hp b d) x

include hc

omit [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
    [Fintype ↥(divisorComponents (fiberDivisorSection hp b))] in
omit [T1Space B] in
theorem connected_fiber_support :
    IsConnected {x | (fiberDivisorSection hp b).val x = 0} := by
  rwa [fiberDivisor_support]

omit [T1Space B] in
/-- Zariski's lemma, with the integral generator of the kernel. -/
theorem fiber_kernel (x : ↥(divisorComponents (fiberDivisorSection hp b)) → ℤ) :
    D.componentMatrix d *ᵥ x = 0 ↔
      ∃ k : ℤ, ∀ i, x i = k * (D.primitiveWeight i : ℤ) :=
  D.componentMatrix_kernel d (connected_fiber_support hp b hc)
    (D.component_degree_fiber hp b d) x

omit [T1Space B] in
theorem fiber_eq_zero_iff (x : ↥(divisorComponents (fiberDivisorSection hp b)) → ℤ) :
    x ⬝ᵥ D.componentMatrix d *ᵥ x = 0 ↔
      ∃ k : ℤ, ∀ i, x i = k * (D.primitiveWeight i : ℤ) :=
  D.componentMatrix_int_eq_zero_iff d (connected_fiber_support hp b hc)
    (D.component_degree_fiber hp b d) x

omit [T1Space B] in
theorem fiber_diagonal_neg [Nontrivial ↥(divisorComponents (fiberDivisorSection hp b))]
    (i : ↥(divisorComponents (fiberDivisorSection hp b))) :
    D.componentMatrix d i i < 0 :=
  D.componentMatrix_diagonal_neg i d (connected_fiber_support hp b hc)
    (D.component_degree_fiber hp b d)

omit [T1Space B] in
theorem fiber_primitive_numericallyConnected :
    D.primitiveDivisor.IsNumericallyConnected d :=
  D.primitive_numericallyConnected d (connected_fiber_support hp b hc)
    (D.component_degree_fiber hp b d)

omit [T1Space B] in
theorem fiber_isNumericallyConnected_iff :
    D.IsNumericallyConnected d ↔ D.multiplicity = 1 :=
  D.isNumericallyConnected_iff_multiplicity_eq_one d (connected_fiber_support hp b hc)
    (D.component_degree_fiber hp b d)

include d in
omit [T1Space B] in
theorem existsUnique_constant_primitive_fiber
    (v : moduleCohomology (divisorStructureModule D.primitiveSection) 0) :
    ∃! c : ℂ, c • divisorOne D.primitiveSection = v :=
  (D.fiber_primitive_numericallyConnected hp b d hc).existsUnique_constant D.primitiveDivisor d v

omit [T1Space B] in
/-- A section supported on the fiber, of degree zero on every component,
is a power of the primitive equation up to an isomorphism. -/
theorem exists_iso_primitive_pow_of_fiber (h : ∀ x, s.val x = 0 → p x = b)
    (hk : ∀ i, (D.componentDivisor i).degree d L = 0) :
    ∃ (n : ℕ) (e : L.Iso (D.primitiveLine.power n)),
      e.sectionsEquiv s = D.primitiveLine.powSection D.primitiveSection n := by
  exact ⟨_,D.exists_iso_primitive_pow_of_degree_zero d (connected_fiber_support hp b hc)
    (D.component_degree_fiber hp b d) (a := s)
    (fun x hx ↦ (fiberDivisorSection_zero_iff hp b x).2 (h x hx)) hk⟩

end LineCocycle.IsCompactDivisor

end ComplexGeometry
