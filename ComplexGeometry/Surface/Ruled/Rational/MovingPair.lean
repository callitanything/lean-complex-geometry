module

import ComplexGeometry.Surface.AlgebraicDimension.MovingDenominator
import ComplexGeometry.Divisor.Structure.DivisorSum
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection

/-!
# Removing fixed components without losing fiber degree
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {d : finrank ℂ E = 2} {ι : Type*} {F : LineCocycle E X ι}
variable {u : F.sections} {S : Set X}

/-- Two sections independent along a reduced irreducible fiber still
have degree one after cancellation. Multiplying the second section by
the fiber equation then gives the pair used in the plane construction. -/
theorem IsReducedSection.exists_moving_pair {κ : Type*} {L : LineCocycle E X κ}
    (h : F.IsReducedSection u S) (hi : IsIrreducibleAnalyticSubset E S)
    (hn : F.IsNefOnCurves d) (hl : F.intersectionNumber d L = 1)
    {s t : L.sections} {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (hs : s.val x ≠ 0) (ht : t.val x = 0) (ht' : t.val y ≠ 0) :
    ∃ (A : LineCocycle E X X) (s : A.sections) (t : (F.tensor A).sections),
      F.intersectionNumber d A = 1 ∧ Dense {x | s.val x ≠ 0} ∧
      Dense {x | t.val x ≠ 0} ∧ (commonZeros s t).Finite := by
  have hs' : s ≠ 0 := fun he ↦ hs (by rw [he]; rfl)
  obtain ⟨A,p,q,b,rfl,rfl,hb,hq,hf,_⟩ := exists_pencil_factor d (L.dense_nonzero hs') t
  rw [Hom.mapSections_apply] at hs ht ht'
  have hx' := left_ne_zero_of_mul hs
  have hqx := right_ne_zero_of_mul hs
  have hpx := (mul_eq_zero.mp ht).resolve_left hx'
  have hpy := right_ne_zero_of_mul ht'
  have hp := A.dense_nonzero (s := p) (fun he ↦ hpy (by rw [he]; rfl))
  have hp' := (IsCompactDivisor.of_dense hp).finite_commonZeros_of_irreducible d h hi
    (fun he ↦ hpy (he hy))
  have hm := (intersectionNumber_pos_iff d hp hp').mpr
    ⟨x,hpx,(h.eq_zero_iff x).mpr hx⟩
  rw [intersectionNumber_comm] at hm
  have hn' := hn.intersection_nonneg (K := A.homLine L) hb
  rw [intersectionNumber_homLine_right,hl] at hn'
  refine ⟨A,q,F.tensorSections A u p,by omega,hq,dense_nonzero_tensorSections h.dense_nonzero hp,?_⟩
  have hq' := (IsCompactDivisor.of_dense hq).finite_commonZeros_of_irreducible d h hi
    (fun he ↦ hqx (he hx))
  apply (hq'.union hf).subset
  rintro z ⟨hz,hz'⟩
  rw [tensorSections_apply] at hz'
  exact (mul_eq_zero.mp hz').imp (fun hu ↦ ⟨hz,hu⟩) (fun hpz ↦ ⟨hz,hpz⟩)

end ComplexGeometry.LineCocycle
