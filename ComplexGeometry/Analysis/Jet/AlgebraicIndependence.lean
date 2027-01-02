module

import ComplexGeometry.Analysis.Jet.Independence
import ComplexGeometry.Algebra.Polynomial.ExponentSums
import ComplexGeometry.Algebra.Polynomial.HomogeneousValues
public import ComplexGeometry.Algebra.Polynomial.ExponentBox
public import ComplexGeometry.Analysis.Jet.Initial
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Algebraic independence from affine independence of initial exponents
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Radial

open Polynomial

open scoped Topology

variable {ι A : Type*} [CommRing A] [Algebra ℂ A]
  {m : MonomialOrder ι} {d n : ℕ} {a : Fin (n + 1) → ι →₀ ℕ}
  {x : Fin (n + 1) → A} {F : Fin (n + 1) → (ι → ℂ) → ℂ}

/-- An evaluation preserves the grading and takes each generator to the
corresponding local coefficient times a fixed positive power of the variable. -/
theorem algebraicIndependent_of_initial (hd : 0 < d)
    (φ : (ι → ℂ) → A →ₐ[ℂ] ℂ[X])
    (hφ : ∀ v i, φ v (x i) = C (F i v) * X ^ d)
    (hf : ∀ i, HasInitial m (F i) (a i))
    (ha : LinearIndependent ℚ (fun i : Fin n ↦
      exponentVector (a i.succ) - exponentVector (a 0))) :
    AlgebraicIndependent ℂ x := by
  refine algebraicIndependent_of_homogeneous_values φ hφ hd ?_
  intro k s c hs hk hc he
  let A' (u : Fin (n + 1) →₀ ℕ) := ∑ i, u i • a i
  let G (u : Fin (n + 1) →₀ ℕ) := ∏ i, F i ^ u i
  have hu : InjOn A' s := by
    intro u hu v hv huv
    have ht : ∑ i, u i = ∑ i, v i := by
      rw [← Finsupp.degree_eq_sum, ← Finsupp.degree_eq_sum, hk u hu, hk v hv]
    exact Finsupp.ext fun i ↦ congrFun (exponent_sums_injective ha ht huv) i
  have hg (u) (_ : u ∈ s) : HasInitial m (G u) (A' u) :=
    hasInitial_prod (fun i _ ↦ (hf i).pow (u i))
  refine no_local_relation hs hg hu hc (Filter.Eventually.of_forall fun v ↦ ?_)
  simpa only [G, Finset.prod_apply, Pi.pow_apply] using he v

end ComplexGeometry.Radial
