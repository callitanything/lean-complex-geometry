module

import ComplexGeometry.Algebra.AlternatingForm.ThreeMinors
import ComplexGeometry.Algebra.LinearMap.ConjugateRelation
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# A nonzero signed area between two coefficients of a relation
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open scoped ComplexConjugate

private theorem im_ne_zero_of_minor {x y : ℂ} (h : x * conj y - y * conj x ≠ 0) :
    (y * conj x).im ≠ 0 := by
  intro hz
  apply h
  rw [sub_eq_zero,← Complex.conj_eq_iff_im.mpr hz, map_mul, starRingEnd_self_apply, mul_comm]

theorem exists_nonzero_area_of_relation {V : Type*} [AddCommGroup V] [Module ℂ V]
    {v : Fin 3 → V} (hv : LinearIndependent ℝ v)
    {u : Fin 3 → ℂ} (hn : u ≠ 0) (hu : (∑ i, u i • v i) = 0) :
    ∃ i j, (u j * conj (u i)).im ≠ 0 := by
  have hc := linearIndependent_relation_conj (v := v)
    (fun a ↦ Fintype.linearIndependent_iff.mp hv a) hn hu
  rcases exists_ne_zero_minor_three hc with h | h | h
  · exact ⟨0,1,im_ne_zero_of_minor h⟩
  · exact ⟨1,2,im_ne_zero_of_minor h⟩
  · exact ⟨2,0,im_ne_zero_of_minor h⟩

end ComplexGeometry
