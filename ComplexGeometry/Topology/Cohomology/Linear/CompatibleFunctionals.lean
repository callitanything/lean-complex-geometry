module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Prod

/-!
# Extension of compatible linear functionals
-/

public section

namespace ComplexGeometry

variable {K A B C : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C]

/-- A functional vanishing on the kernel factors through the given linear map. -/
theorem exists_functional_of_ker_le (p : A →ₗ[K] B) (f : A →ₗ[K] K)
    (h : ∀ x, p x = 0 → f x = 0) :
    ∃ g : B →ₗ[K] K, g.comp p = f := by
  have hker : LinearMap.ker p ≤ LinearMap.ker f := by
    intro x hx
    exact h x hx
  let q : (LinearMap.range p) →ₗ[K] K :=
    ((LinearMap.ker p).liftQ f hker).comp p.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := q.exists_extend
  refine ⟨g, ?_⟩
  ext x
  have hh := LinearMap.congr_fun hg ⟨p x, LinearMap.mem_range_self p x⟩
  simpa [q] using hh

/-- Functionals with compatible values on every relation have a common extension. -/
theorem exists_common_functional (i : B →ₗ[K] A) (j : C →ₗ[K] A)
    (b : B →ₗ[K] K) (c : C →ₗ[K] K)
    (h : ∀ x y, i x = j y → b x = c y) :
    ∃ a : A →ₗ[K] K, a.comp i = b ∧ a.comp j = c := by
  let p : B × C →ₗ[K] A := i.coprod (-j)
  let f : B × C →ₗ[K] K := b.coprod (-c)
  have hker : ∀ z, p z = 0 → f z = 0 := by
    rintro ⟨x,y⟩ hz
    have he : i x = j y := sub_eq_zero.mp (by simpa [p, LinearMap.coprod_apply, sub_eq_add_neg] using hz)
    have hh : b x - c y = 0 := sub_eq_zero.mpr (h x y he)
    simpa [f, LinearMap.coprod_apply, sub_eq_add_neg] using hh
  obtain ⟨a, ha⟩ := exists_functional_of_ker_le p f hker
  refine ⟨a, ?_, ?_⟩
  · ext x
    have hh := LinearMap.congr_fun ha (x,0)
    simpa [p, f, LinearMap.coprod_apply] using hh
  · ext y
    have hh := LinearMap.congr_fun ha (0,y)
    have hh' : -a (j y) = -c y := by simpa [p, f, LinearMap.coprod_apply] using hh
    exact neg_injective hh'

end ComplexGeometry
