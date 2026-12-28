module

public import ComplexGeometry.Algebra.Lattice.Complex.ProductLattice
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# A prescribed cyclic factor in a quotient of the square lattice
-/

public section

namespace ComplexGeometry

theorem squareLattice_re_integer (u : squareLattice) : ∃ a : ℤ, (u : ℂ).re = a := by
  have h := (Complex.basisOneI.mem_span_iff_repr_mem ℤ u.val).mp u.property 0
  obtain ⟨a, ha⟩ := h
  exact ⟨a, by simpa [Complex.coe_basisOneI_repr] using ha.symm⟩

theorem squareLattice_periods :
    ∃ x y : squareLattice, (x : ℂ) = 1 ∧ (y : ℂ) = Complex.I ∧
      (∀ z : squareLattice, ∃ a b : ℤ, z = a • x + b • y) ∧
      ∀ m : ℕ, Nonempty ((squareLattice ⧸ AddSubgroup.zmultiples (m • y)) ≃+ ℤ × ZMod m) := by
  classical
  let b := Complex.basisOneI.restrictScalars ℤ
  let x : squareLattice := b 0
  let y : squareLattice := b 1
  have hx : (x : ℂ) = 1 := by simp [x, b, Complex.coe_basisOneI]
  have hy : (y : ℂ) = Complex.I := by simp [y, b, Complex.coe_basisOneI]
  refine ⟨x, y, hx, hy, ?_, ?_⟩
  · intro z
    refine ⟨b.repr z 0, b.repr z 1, ?_⟩
    simpa only [Fin.sum_univ_two] using (b.sum_repr z).symm
  · intro m
    let q : squareLattice →+ ℤ × ZMod m :=
      { toFun := fun z ↦ (b.repr z 0, (b.repr z 1 : ZMod m))
        map_zero' := by simp
        map_add' := by intro z w; simp }
    have hker : q.ker = AddSubgroup.zmultiples (m • y) := by
      ext z
      rw [AddMonoidHom.mem_ker, AddSubgroup.mem_zmultiples_iff]
      constructor
      · intro hz
        have hz0 : b.repr z 0 = 0 := congrArg Prod.fst hz
        have hz1 : (b.repr z 1 : ZMod m) = 0 := congrArg Prod.snd hz
        obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz1
        refine ⟨c, ?_⟩
        apply b.ext_elem
        intro k
        fin_cases k
        · simp [hz0, y]
        · simp [hc, y, mul_comm]
      · rintro ⟨c, rfl⟩
        simp [q, y]
    have hsurj : Function.Surjective q := by
      rintro ⟨a, z⟩
      obtain ⟨c, rfl⟩ := ZMod.intCast_surjective z
      refine ⟨a • x + c • y, ?_⟩
      simp [q, x, y]
    rw [← hker]
    exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective q hsurj⟩

end ComplexGeometry
