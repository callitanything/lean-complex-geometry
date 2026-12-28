module

public import ComplexGeometry.Surface.Divisor.Cohomology.CompactDivisorCohomology
public import ComplexGeometry.Surface.Fibration.Divisor.FibreConstants

/-!
# First cohomology of the structure module of a compact fibre
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))
  [PreconnectedSpace X] (d : finrank ℂ E = 2)

omit [T2Space X] in
include hpr hc in
theorem isCompactDivisor_of_connected_fibres :
    IsCompactDivisor (fibreDivisorSection hp b) := by
  let : Nonempty B := ⟨b⟩
  let : Infinite B := infinite_curve B
  obtain ⟨c,hcb⟩ := exists_ne b
  obtain ⟨x,hx⟩ := (hc c).nonempty
  exact compact_fibreDivisorSection hp b hpr ⟨x,(show p x = c from hx).trans_ne hcb⟩

include hpr hc d in
theorem arithmeticGenus_eq_finrank_fibre :
    arithmeticGenus (fibreDivisorSection hp b) =
      (finrank ℂ (moduleCohomology (divisorStructureModule (fibreDivisorSection hp b)) 1) : ℤ) := by
  have D := isCompactDivisor_of_connected_fibres hp b hpr hc
  have he : moduleEulerChar (divisorStructureModule (fibreDivisorSection hp b)) =
      moduleIndex01 (divisorStructureModule (fibreDivisorSection hp b)) :=
    D.moduleEulerChar_eq d (LineCocycle.trivial E X)
  rw [arithmeticGenus,he,moduleIndex01,finrank_divisorStructure_fibre hp b hpr hc d]
  simp

end ComplexGeometry
