module

public import ComplexGeometry.Surface.Fibration.Intersection.FibreIntersection

/-!
# The intersection matrix and primitive divisor of a connected compact fibre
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
  (D : IsCompactDivisor (fibreDivisorSection hp b))
  [Fintype ↥(divisorComponents (fibreDivisorSection hp b))]
  (hc : IsConnected (p ⁻¹' {b}))

theorem fibre_nonpos (x : ↥(divisorComponents (fibreDivisorSection hp b)) → ℤ) :
    x ⬝ᵥ D.componentMatrix d *ᵥ x ≤ 0 :=
  D.componentMatrix_nonpos d (D.component_degree_fibre hp b d) x

include hc

omit [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
    [Fintype ↥(divisorComponents (fibreDivisorSection hp b))] in
theorem connected_fibre_support :
    IsConnected {x | (fibreDivisorSection hp b).val x = 0} := by
  rwa [fibreDivisor_support]

/-- Zariski's lemma, with the integral generator of the kernel. -/
theorem fibre_kernel (x : ↥(divisorComponents (fibreDivisorSection hp b)) → ℤ) :
    D.componentMatrix d *ᵥ x = 0 ↔
      ∃ k : ℤ, ∀ i, x i = k * (D.primitiveWeight i : ℤ) :=
  D.componentMatrix_kernel d (connected_fibre_support hp b hc)
    (D.component_degree_fibre hp b d) x

theorem fibre_eq_zero_iff (x : ↥(divisorComponents (fibreDivisorSection hp b)) → ℤ) :
    x ⬝ᵥ D.componentMatrix d *ᵥ x = 0 ↔
      ∃ k : ℤ, ∀ i, x i = k * (D.primitiveWeight i : ℤ) :=
  D.componentMatrix_int_eq_zero_iff d (connected_fibre_support hp b hc)
    (D.component_degree_fibre hp b d) x

theorem fibre_diagonal_neg [Nontrivial ↥(divisorComponents (fibreDivisorSection hp b))]
    (i : ↥(divisorComponents (fibreDivisorSection hp b))) :
    D.componentMatrix d i i < 0 :=
  D.componentMatrix_diagonal_neg i d (connected_fibre_support hp b hc)
    (D.component_degree_fibre hp b d)

theorem fibre_primitive_numericallyConnected :
    D.primitiveDivisor.IsNumericallyConnected d :=
  D.primitive_numericallyConnected d (connected_fibre_support hp b hc)
    (D.component_degree_fibre hp b d)

theorem fibre_isNumericallyConnected_iff :
    D.IsNumericallyConnected d ↔ D.multiplicity = 1 :=
  D.isNumericallyConnected_iff_multiplicity_eq_one d (connected_fibre_support hp b hc)
    (D.component_degree_fibre hp b d)

include d in
theorem existsUnique_constant_primitive_fibre
    (v : moduleCohomology (divisorStructureModule D.primitiveSection) 0) :
    ∃! c : ℂ, c • divisorOne D.primitiveSection = v :=
  (D.fibre_primitive_numericallyConnected hp b d hc).existsUnique_constant D.primitiveDivisor d v

/-- A section supported on the fibre, of degree zero on every component,
is a power of the primitive equation up to an isomorphism. -/
theorem exists_iso_primitive_pow_of_fibre (h : ∀ x, s.val x = 0 → p x = b)
    (hk : ∀ i, (D.componentDivisor i).degree d L = 0) :
    ∃ (n : ℕ) (e : L.Iso (D.primitiveLine.power n)),
      e.sectionsEquiv s = D.primitiveLine.powSection D.primitiveSection n := by
  exact ⟨_,D.exists_iso_primitive_pow_of_degree_zero d (connected_fibre_support hp b hc)
    (D.component_degree_fibre hp b d) (a := s)
    (fun x hx ↦ (fibreDivisorSection_zero_iff hp b x).2 (h x hx)) hk⟩

end LineCocycle.IsCompactDivisor

end ComplexGeometry
