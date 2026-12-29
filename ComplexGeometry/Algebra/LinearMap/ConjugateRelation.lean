module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Analysis.Complex.Basic

/-!
# Complex conjugation of a relation among real independent vectors
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module
open scoped ComplexConjugate

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι]

theorem linearIndependent_relation_conj {v : ι → V}
    (hi : ∀ a : ι → ℝ, (∑ i, (a i : ℂ) • v i) = 0 → ∀ i, a i = 0)
    {u : ι → ℂ} (hn : u ≠ 0) (hu : (∑ i, u i • v i) = 0) :
    LinearIndependent ℂ ![u, fun i ↦ conj (u i)] := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  change u j ≠ 0 at hj
  have hj' : conj (u j) ≠ 0 := by simpa using hj
  apply linearIndependent_fin2.mpr
  constructor
  · intro h
    exact hj' (congrFun h j)
  intro t ht
  have he (i) : t * conj (u i) = u i := congrFun ht i
  let a (i : ι) := (conj (u j) * u i).re
  have ha (i : ι) : (a i : ℂ) = conj (u j) * u i := by
    apply Complex.conj_eq_iff_re.mp
    rw [map_mul,starRingEnd_self_apply]
    calc
      u j * conj (u i) = t * conj (u j) * conj (u i) := by rw [he]
      _ = conj (u j) * (t * conj (u i)) := by ring
      _ = conj (u j) * u i := by rw [he]
  have hs : (∑ i, (a i : ℂ) • v i) = 0 := by
    simp_rw [ha, mul_smul]
    rw [← Finset.smul_sum,hu,smul_zero]
  have hz := ha j
  rw [hi a hs j,Complex.ofReal_zero] at hz
  exact (mul_ne_zero hj' hj) hz.symm

end ComplexGeometry
