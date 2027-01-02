module

import ComplexGeometry.Surface.Divisor.Cohomology.CompactComponentInduction
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorWeight

/-!
# Component formula for additive invariants of an ambient line
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

universe u

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι : Type u} {κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))

/-- Compute an additive invariant of the divisor line by removing
reduced components. The ambient manifold need not be compact. -/
theorem sum_weight_mul
    (f : ∀ {μ : Type u}, LineCocycle E X μ → ℤ)
    (w : ↥(divisorComponents s) → ℤ)
    (hu : ∀ {μ : Type u} (J : LineCocycle E X μ), J.IsTrivial → f J = 0)
    (hs : ∀ {μ : Type u} (J : LineCocycle E X μ) (j : ↥(divisorComponents s)),
      f ((D.component j).reducedLine.homLine J) = f J - w j) :
    ∑ᶠ j : ↥(divisorComponents s), (D.weight j : ℤ) * w j = f L := by
  classical
  let := D.finite.fintype
  rw [finsum_eq_sum_of_fintype]
  refine D.induction (fun J t ↦ ∑ j, ((J.orderAlong t (D.arc j)).toNat : ℤ) * w j = f J) ?_ ?_
  · intro μ J t h
    rw [hu J ⟨t,h⟩]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [(orderAlong_eq_zero (D.transverse j).1).mpr (h _)]
      simp
  · intro μ J t j g _ ht hg ih
    have he (i : ↥(divisorComponents s)) :
        ((J.orderAlong t (D.arc i)).toNat : ℤ) * w i =
        ((((D.component j).reducedLine.homLine J).orderAlong g (D.arc i)).toNat : ℤ) * w i +
          if i = j then w i else 0 := by
      rw [D.order_remove i ht j g hg]
      split <;> simp [add_mul]
    simp_rw [he]
    rw [Finset.sum_add_distrib,ih,hs]
    simp

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
