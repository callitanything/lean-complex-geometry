module

public import Mathlib.GroupTheory.Torsion
public import Mathlib.Algebra.Module.Pi

/-!
# Torsion subgroup of an abelian group with a free part
-/

public section

namespace ComplexGeometry

theorem torsion_equiv_finite_summand {G F : Type*} [AddCommGroup G] [AddCommGroup F]
    [Finite F] {n : ℕ} (e : G ≃+ (Fin n → ℤ) × F) :
    Nonempty (AddCommGroup.torsion G ≃+ F) := by
  let p : AddCommGroup.torsion G →+ F :=
    (AddMonoidHom.snd (Fin n → ℤ) F).comp (e.toAddMonoidHom.comp (AddCommGroup.torsion G).subtype)
  have hfirst (x : AddCommGroup.torsion G) : (e x.val).1 = 0 := by
    obtain ⟨k, hk, hkx⟩ := x.property.exists_nsmul_eq_zero
    have hh : k • (e x.val).1 = 0 := by
      let q : G →+ (Fin n → ℤ) := (AddMonoidHom.fst (Fin n → ℤ) F).comp e.toAddMonoidHom
      change k • q x.val = 0
      rw [← map_nsmul, hkx, map_zero]
    funext j
    have hj := congrFun hh j
    change k • (e x.val).1 j = 0 at hj
    rw [nsmul_eq_mul] at hj
    exact (mul_eq_zero.mp hj).resolve_left (by exact_mod_cast hk.ne')
  have hinj : Function.Injective p := by
    intro x y hxy
    apply Subtype.ext
    apply e.injective
    apply Prod.ext
    · rw [hfirst x, hfirst y]
    · exact hxy
  have hsurj : Function.Surjective p := by
    intro y
    have hy : IsOfFinAddOrder (e.symm (0, y)) := by
      apply e.symm.toAddMonoidHom.isOfFinAddOrder
      exact (AddMonoidHom.inr (Fin n → ℤ) F).isOfFinAddOrder (isAddTorsion_of_finite y)
    refine ⟨⟨e.symm (0, y), hy⟩, ?_⟩
    simp [p]
  exact ⟨AddEquiv.ofBijective p ⟨hinj, hsurj⟩⟩

end ComplexGeometry
