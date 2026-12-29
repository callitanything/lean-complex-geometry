module

public import ComplexGeometry.Surface.Resolution.SingularCurvePoints
public import ComplexGeometry.Surface.Elliptic.Vertical.FibreExcess

/-!
# Finiteness of the singular points on finitely many fibre supports
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p) (S : Set B) [Fintype S]

include hp hs in
/-- Only finitely many points on a finite list of fibres fail to be
regular on the corresponding reduced support. -/
theorem finite_singular_fibre_supports (d : finrank ℂ E = 2) :
    {x | p x ∈ S ∧ x ∉ hypersurfaceRegularLocus E (p ⁻¹' {p x})}.Finite := by
  have h (b : S) :
      (p ⁻¹' {b.val} \ hypersurfaceRegularLocus E (p ⁻¹' {b.val})).Finite := by
    have ha := (IsCompactDivisor.of_surjective_fibre hp b.val hs).hypersurface
    rw [fibreDivisor_support] at ha
    exact (ha.finite_singularOn d isCompact_univ).subset fun x hx ↦ ⟨mem_univ x,hx⟩
  exact (Set.finite_iUnion h).subset fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨p x,hx.1⟩,show x ∈ p ⁻¹' {p x} \ hypersurfaceRegularLocus E
      (p ⁻¹' {p x}) from ⟨rfl,hx.2⟩⟩

end ComplexGeometry
