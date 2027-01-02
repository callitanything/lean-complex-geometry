module

public import ComplexGeometry.Surface.Blowup.Transform.StrictIntersection
import ComplexGeometry.Divisor.Meridian.TransverseCount
import ComplexGeometry.Surface.Blowup.Transform.StrictGenus
import ComplexGeometry.Surface.Blowup.Numerical.AdjunctionTransform
public import ComplexGeometry.Surface.Intersection.Cycle.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Surface.Blowup.Transform.TransformIntersection

/-!
# The intersection zero-cycle before and after blowing up a point
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Module
open scoped RiemannSphere

namespace PointBlowup

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections} (ha : L.multiplicityAt s a ≠ ⊤)
  (hb : K.multiplicityAt t a ≠ ⊤)
  [CompactSpace X] (hs : Dense {x | s.val x ≠ 0}) (hf : (commonZeros s t).Finite)

omit [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] in
theorem mapDomain_blowdown_of_ne (D : PointBlowup e a →₀ ℤ) {x : X} (hx : x ≠ a) :
    D.mapDomain (blowdown e a) x = D (lift e a x) := by
  refine mapDomain_apply_unique _ _ _ _ rfl ?_
  intro p hp
  subst x
  exact (PointReplacement.lift_base hx).symm

include hs

/-- Strict transform of the first divisor and total transform of the second. -/
theorem mapDomain_intersectionCycle_strict_total :
    (intersectionCycle (finite_commonZeros_strict_total e a ha hf)).mapDomain (blowdown e a) =
      intersectionCycle hf := by
  apply cycle_eq_of_degree a
  · rw [Finsupp.degree_mapDomain,
      degree_intersectionCycle_eq (finrank_eq_two e) (dense_ne_zero_strictTransform e a s ha hs),
      degree_intersectionCycle_eq (finrank_eq_two e) hs,intersectionNumber_comm]
    exact (intersectionNumber_pullback_transformLine e a K L _).trans
      (intersectionNumber_comm (finrank_eq_two e) K L)
  intro x hx
  rw [mapDomain_blowdown_of_ne e a _ hx,intersectionCycle_apply,intersectionCycle_apply]
  exact congrArg (Nat.cast : ℕ → ℤ) (localIntersection_strict_total e a ha (p := lift e a x) hx)

/-- Two strict transforms leave an extra term at the center. -/
theorem intersectionCycle_strict_strict :
    intersectionCycle hf =
      (intersectionCycle (finite_commonZeros_strict_strict e a ha hb hf)).mapDomain (blowdown e a) +
        Finsupp.single a ((L.multiplicityAt s a).toNat * ((K.multiplicityAt t a).toNat : ℤ)) := by
  apply cycle_eq_of_degree a
  · rw [map_add,Finsupp.degree_single,Finsupp.degree_mapDomain,
      degree_intersectionCycle_eq (finrank_eq_two e) hs,
      degree_intersectionCycle_eq (finrank_eq_two e) (dense_ne_zero_strictTransform e a s ha hs),
      intersectionNumber_strictTransformLine,sub_add_cancel]
  intro x hx
  rw [add_apply,Finsupp.single_eq_of_ne hx,add_zero,mapDomain_blowdown_of_ne e a _ hx,
    intersectionCycle_apply,intersectionCycle_apply]
  exact congrArg (Nat.cast : ℕ → ℤ) (localIntersection_strict_strict e a ha hb (p := lift e a x) hx).symm

end PointBlowup

end ComplexGeometry
