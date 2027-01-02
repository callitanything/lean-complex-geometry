module

import ComplexGeometry.LineBundle.Root.Cover.Euler
import ComplexGeometry.Surface.Intersection.Pairing.Torsion
import ComplexGeometry.Surface.AlgebraicDimension.RiemannRoch
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Adjunction.RiemannRochSubgroup
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Euler characteristics of torsion powers on compact surfaces
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X]
  {ι : Type*} {L : LineCocycle E X ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (d : finrank ℂ E = 2)

theorem IsTorsion.holomorphicEulerChar_power_of_mem (ht : L.IsTorsion)
    (hd : L.picardClass ∈ PicardGroup.riemannRochSubgroup d) (i : ℤ) :
    (L.power i).holomorphicEulerChar = structureEulerChar E X := by
  have hr := (L.power i).surfaceRiemannRoch_of_mem d (by
    rw [picardClass_power]
    exact (PicardGroup.riemannRochSubgroup d).zpow_mem hd i)
  rw [intersectionNumber_power_right, intersectionNumber_power_right,
    ht.intersectionNumber_right_eq_zero, ht.intersectionNumber_right_eq_zero] at hr
  omega

namespace Root

/-- The full root cover may be disconnected and the exponent need not
equal the order in the Picard group. -/
theorem structureEulerChar_eq_mul_of_mem
    (hd : L.picardClass ∈ PicardGroup.riemannRochSubgroup d) :
    structureEulerChar E (L.Root s hn hs) = n * structureEulerChar E X := by
  have ht : L.IsTorsion := ⟨n,hn,s,hs⟩
  rw [structureEulerChar_eq_sum]
  simp only [ht.holomorphicEulerChar_power_of_mem d hd, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

variable [ConnectedSpace X]

include d in
theorem structureEulerChar_eq_mul_of_algebraicDimension_two (ha : algebraicDimension E X = 2) :
    structureEulerChar E (L.Root s hn hs) = n * structureEulerChar E X :=
  structureEulerChar_eq_mul_of_mem d (by
    rw [riemannRochSubgroup_eq_top_of_algebraicDimension_two d ha]
    trivial)

end Root

end ComplexGeometry.LineCocycle
