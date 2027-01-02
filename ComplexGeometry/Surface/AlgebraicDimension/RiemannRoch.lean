module

public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Adjunction.RiemannRochSubgroup
import ComplexGeometry.LineBundle.Meromorphic.HomogeneousProducts
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Adjunction.ArithmeticAdjunction
import ComplexGeometry.Surface.AlgebraicDimension.BigDivisor
import ComplexGeometry.Surface.AlgebraicDimension.PositivePencil
import ComplexGeometry.Surface.Blowup.Numerical.RiemannRoch

/-!
# Surface Riemann–Roch for every line in algebraic dimension two
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {s t : L.sections}
variable [ConnectedSpace M] (d : finrank ℂ E = 2) (ha : algebraicDimension E M = 2)

include ha

theorem riemannRochSubgroup_eq_top_of_algebraicDimension_two :
    PicardGroup.riemannRochSubgroup (X := M) d = ⊤ := by
  obtain ⟨A, s, _, hs, _, _, hp, _⟩ := exists_positive_pencil d ha
  apply top_unique
  intro a _
  obtain ⟨B, rfl⟩ := PicardGroup.exists_presentation a
  obtain ⟨n, t, ht⟩ := (eventually_nonzero_twist d B hs hp).exists
  have hb := mem_riemannRochSubgroup_of_section d ((B.tensor (A.power n)).dense_nonzero ht)
  have hc := mem_riemannRochSubgroup_of_section d (dense_powSection hs n)
  simpa only [picardClass_tensor, mul_div_cancel_right] using
    (PicardGroup.riemannRochSubgroup (X := M) d).div_mem hb hc

/-- The Euler characteristic here is the alternating sum in all degrees. -/
theorem surfaceRiemannRoch_of_algebraicDimension_two (L : LineCocycle E M ι) :
    2 * (L.holomorphicEulerChar - structureEulerChar E M) =
      L.intersectionNumber d L - (canonicalLine E M).intersectionNumber d L :=
  L.surfaceRiemannRoch_of_mem d (by
    rw [riemannRochSubgroup_eq_top_of_algebraicDimension_two d ha]; trivial)

/-- The polynomial in any integral power, with the denominator cleared. -/
theorem surfaceRiemannRoch_power_of_algebraicDimension_two (L : LineCocycle E M ι) (m : ℤ) :
    2 * ((L.power m).holomorphicEulerChar - structureEulerChar E M) =
      m ^ 2 * L.intersectionNumber d L -
      m * (canonicalLine E M).intersectionNumber d L := by
  rw [surfaceRiemannRoch_of_algebraicDimension_two d ha, intersectionNumber_power_left,
    intersectionNumber_power_right, intersectionNumber_power_right]
  ring

theorem canonicalEuler_of_algebraicDimension_two (m : ℤ) :
    2 * ((canonicalLine E M).power m).holomorphicEulerChar =
      m * (m - 1) * (canonicalLine E M).intersectionNumber d (canonicalLine E M) +
      2 * structureEulerChar E M := by
  linarith only [surfaceRiemannRoch_power_of_algebraicDimension_two d ha (canonicalLine E M) m]

end ComplexGeometry.LineCocycle
