module

import ComplexGeometry.Surface.Divisor.Cohomology.CompactComponentInduction
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorWeight
import ComplexGeometry.Divisor.Residual.ResidualValue
import ComplexGeometry.Surface.Intersection.Local.LengthAdditivity

/-!
# Local intersection as the weighted sum over the irreducible components
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))
  [T2Space X] (d : finrank ℂ E = 2)

include d in
theorem localIntersection_eq_sum (ho : IsolatedCommonZeroAt s a x)
    [Fintype ↥(divisorComponents s)] :
    localIntersection s a x =
      ∑ j : ↥(divisorComponents s), D.weight j *
        localIntersection (D.component j).reducedSection a x := by
  classical
  let f := fun j ↦ localIntersection (D.component j).reducedSection a x
  suffices IsolatedCommonZeroAt s a x → localIntersection s a x =
      ∑ j, (L.orderAlong s (D.arc j)).toNat * f j from this ho
  refine D.induction (fun J t ↦ IsolatedCommonZeroAt t a x → localIntersection t a x =
      ∑ j, (J.orderAlong t (D.arc j)).toNat * f j) ?_ ?_
  · intro μ J t h _
    rw [localIntersection_eq_zero t a x (fun hx ↦ h x hx.1)]
    symm
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [(orderAlong_eq_zero (D.transverse j).1).mpr (h _)]
      simp
  · intro μ J t j g _ ht hg ih h
    have he (i : ↥(divisorComponents s)) :
        (J.orderAlong t (D.arc i)).toNat * f i =
        (((D.component j).reducedLine.homLine J).orderAlong g (D.arc i)).toNat * f i +
          if i = j then f i else 0 := by
      rw [D.order_remove i ht j g hg]
      split <;> simp [add_mul]
    have hh : IsolatedCommonZeroAt g a x :=
      h.mono fun _ hy hz ↦ hy (zero_of_residual hg hz)
    have hh' := localIntersection_of_sectionGerm_mul d.ge h.symm hh.symm
      (t := (D.component j).reducedSection) (by rw [← hg,sectionGerm_mapSections])
    rw [localIntersection_comm,hh',localIntersection_comm a g,ih hh,
      localIntersection_comm a (D.component j).reducedSection]
    simp_rw [he]
    rw [Finset.sum_add_distrib]
    simp [f,add_comm]

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
