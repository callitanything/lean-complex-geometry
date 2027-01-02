module

public import ComplexGeometryHRR.SurfaceStructureEuler
public import ComplexGeometry.Surface.Period.Trace.Periods
public import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod
public import ComplexGeometry.Surface.Intersection.Pairing.RationalVanishing
public import ComplexGeometry.Surface.MinimalModel.Torsion
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare

@[expose] public section

/-! Numerical inputs for the torsion rows with vanishing first Betti number. -/

noncomputable section
namespace ComplexGeometry
open Module LineCocycle IsManifold TauCeti
open scoped ENat ContDiff Manifold TauCeti.ComplexManifold
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

theorem surface_numbers_of_torsion_of_firstBetti_zero
    (d : finrank ℂ E = 2) (ho : 0 < canonicalOrder E X) (hb : firstBettiNumber X = 0) :
    canonicalSquare X d = 0 ∧
      structureEulerChar E X = if canonicalOrder E X = 1 then 2 else 1 := by
  refine ⟨LineCocycle.intersectionNumber_eq_zero_of_rationalFirstChern_eq_zero _
    (rationalFirstChern_eq_zero_of_canonicalOrder_pos ho) d _, ?_⟩
  have hq : finrank ℂ (holomorphicCohomology E X 1) = 0 := by
    have h := SurfaceAnalysis.Potentials.twice_irregularity_le (M := X) d
    rw [hb, zero_add, ← Nat.cast_one (R := ℕ∞), Nat.cast_le] at h
    omega
  have hp : plurigenus E X 1 = if canonicalOrder E X = 1 then 1 else 0 := by
    have hd := (mem_trivialDegrees_iff_order_dvd E X (canonicalOrder E X)).mpr (dvd_refl _)
    rw [plurigenus_of_kodairaDimension_le_zero E X
      (kodairaDimension_eq_zero_of_torsion E X ho hd).le,
      firstPluricanonicalDegree_eq_order_of_torsion E X ho hd]
    simp only [Nat.dvd_one]
  rw [surface_structure_euler d, hq, hp]
  split <;> norm_num

end ComplexGeometry
