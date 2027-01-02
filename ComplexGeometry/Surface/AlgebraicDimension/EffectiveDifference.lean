module

import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.AlgebraicDimension.BigDivisor
import ComplexGeometry.Surface.AlgebraicDimension.PositivePencil

/-!
# Representing every holomorphic line by a difference of effective divisors
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2}

/-- A nonzero section of a positive line and sufficiently large powers
supply both effective divisors. No comparison with top cohomology is needed. -/
theorem exists_effective_difference_of_positive {u : H.sections}
    (hu : Dense {x | u.val x ≠ 0}) (hp : 0 < H.intersectionNumber d H)
    (L : LineCocycle E M ι) :
    ∃ (A B : LineCocycle E M M) (s : A.sections) (t : B.sections),
      s ≠ 0 ∧ t ≠ 0 ∧ Nonempty (L.Iso (B.homLine A)) := by
  obtain ⟨n,v,hv⟩ := (eventually_nonzero_twist d (L.power (-1)) hu hp).exists
  let A := H.power n
  let B := L.homLine A
  have hh : u ≠ 0 := by
    obtain ⟨x,hx⟩ := hu.nonempty
    intro h
    exact hx (by rw [h]; rfl)
  refine ⟨A.centered, B.centered, A.centeredIso.symm.sectionsEquiv (H.powSection u n),
    B.centeredIso.symm.sectionsEquiv v, ?_, ?_, ?_⟩
  · exact (map_ne_zero_iff _ A.centeredIso.symm.sectionsEquiv.injective).mpr
      (powSection_ne_zero hh n)
  · exact (map_ne_zero_iff _ B.centeredIso.symm.sectionsEquiv.injective).mpr hv
  apply (picardClass_eq_iff _ _).mp
  simp only [homLine, picardClass_tensor, picardClass_dual,
    (picardClass_eq_iff _ _).mpr ⟨A.centeredIso⟩, (picardClass_eq_iff _ _).mpr ⟨B.centeredIso⟩]
  simp [B,homLine,picardClass_tensor,picardClass_dual,mul_comm]

theorem exists_effective_difference_of_algebraicDimension_two (d : finrank ℂ E = 2)
    (ha : algebraicDimension E M = 2) (L : LineCocycle E M ι) :
    ∃ (A B : LineCocycle E M M) (s : A.sections) (t : B.sections),
      s ≠ 0 ∧ t ≠ 0 ∧ Nonempty (L.Iso (B.homLine A)) := by
  obtain ⟨H,u,_,hu,_,_,hp,_⟩ := exists_positive_pencil d ha
  exact exists_effective_difference_of_positive hu hp L

end ComplexGeometry.LineCocycle
