module

public import ComplexGeometryHRR.NoetherFormula
public import ComplexGeometryHRR.TorsionSurfaceNumbers
public import ComplexGeometry.Surface.Classification.Table.EnriquesNumbers

@[expose] public section

/-! Euler and second Betti numbers in the two torsion rows with vanishing first Betti number. -/

noncomputable section
namespace ComplexGeometry
open Module LineCocycle IsManifold TauCeti
open scoped ENat ContDiff Manifold TauCeti.ComplexManifold
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

theorem eulerChar_of_torsion_of_firstBetti_zero
    (d : finrank ℂ E = 2) (ho : 0 < canonicalOrder E X) (hb : firstBettiNumber X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
    eulerChar X = if canonicalOrder E X = 1 then 24 else 12 := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
  obtain ⟨hk, hc⟩ := surface_numbers_of_torsion_of_firstBetti_zero d ho hb
  have h := noether_formula X d
  change canonicalSquare X d + eulerChar X = 12 * structureEulerChar E X at h
  rw [hk, zero_add, hc] at h
  change eulerChar X = _
  rw [h]
  split <;> norm_num

theorem IsK3Surface.eulerChar_eq_twentyFour (h : IsK3Surface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
    eulerChar X = 24 := by
  simpa [h.2.1] using eulerChar_of_torsion_of_firstBetti_zero h.1.dimension
    (by rw [h.2.1]; decide) h.firstBettiNumber_eq_zero

theorem IsEnriquesSurface.eulerChar_eq_twelve (h : IsEnriquesSurface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
    eulerChar X = 12 := by
  simpa [h.2.2] using eulerChar_of_torsion_of_firstBetti_zero h.1.dimension
    (by rw [h.2.2]; decide) h.2.1

theorem IsK3Surface.secondBetti_eq_twentyTwo (h : IsK3Surface E X) : bettiNumber X 2 = 22 :=
  h.eulerChar_eq_twentyFour_iff.mp h.eulerChar_eq_twentyFour

theorem IsEnriquesSurface.secondBetti_eq_ten (h : IsEnriquesSurface E X) : bettiNumber X 2 = 10 :=
  h.eulerChar_eq_twelve_iff.mp h.eulerChar_eq_twelve

end ComplexGeometry
