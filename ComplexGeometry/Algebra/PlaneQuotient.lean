module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The quotient of a lattice in a complex line by one nonzero period
-/

public section

namespace ComplexGeometry

theorem exists_plane_quotient_equiv (F : Submodule ℤ ℂ) [DiscreteTopology F]
    [IsZLattice ℝ F] (v : F) (hv : v ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ Nonempty ((F ⧸ AddSubgroup.zmultiples v) ≃+ ℤ × ZMod m) := by
  classical
  let : Module.Free ℤ F := ZLattice.module_free ℝ F
  let : Module.Finite ℤ F := ZLattice.module_finite ℝ F
  let N : Submodule ℤ F := Submodule.span ℤ {v}
  let ev : ℤ ≃ₗ[ℤ] N := LinearEquiv.toSpanNonzeroSingleton ℤ F v hv
  have hr : Module.finrank ℤ N = 1 := by
    rw [← ev.finrank_eq, Module.finrank_self]
  let b := Module.finBasisOfFinrankEq ℤ F
    (show Module.finrank ℤ F = 2 by rw [ZLattice.rank ℝ F, Complex.finrank_real_complex])
  obtain ⟨n, snf⟩ := N.smithNormalForm b
  have hn : n = 1 := by
    have hh := Module.finrank_eq_card_basis snf.bN
    simpa [hr] using hh.symm
  subst n
  let i : Fin 2 := snf.f 0
  let j : Fin 2 := i.rev
  let a : ℤ := snf.a 0
  have ha : a ≠ 0 := by
    intro h
    have hb := snf.snf 0
    simp [a, h] at hb
    exact snf.bN.ne_zero 0 hb
  have hN : N = Submodule.span ℤ {a • snf.bM i} := by
    ext x
    rw [snf.bN.mem_submodule_iff', Submodule.mem_span_singleton]
    simp only [Fin.sum_univ_one, snf.snf, i, a]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c 0, hc.symm⟩
    · rintro ⟨c, hc⟩
      exact ⟨fun _ ↦ c, hc.symm⟩
  have hrev : ∀ t : Fin 2, t ≠ t.rev := by decide
  have hcoords : ∀ t k : Fin 2, k = t ∨ k = t.rev := by decide
  have hij : i ≠ j := hrev i
  let q : F →+ ℤ × ZMod a.natAbs :=
    { toFun := fun x ↦ (snf.bM.repr x j, (snf.bM.repr x i : ZMod a.natAbs))
      map_zero' := by simp
      map_add' := by intro x y; simp }
  have hker : q.ker = AddSubgroup.zmultiples v := by
    rw [← Submodule.span_singleton_toAddSubgroup_eq_zmultiples v]
    change q.ker = N.toAddSubgroup
    ext x
    rw [AddMonoidHom.mem_ker]
    change q x = 0 ↔ x ∈ N
    rw [hN, Submodule.mem_span_singleton]
    constructor
    · intro hx
      have hxj : snf.bM.repr x j = 0 := congrArg Prod.fst hx
      have hxi : (snf.bM.repr x i : ZMod a.natAbs) = 0 := congrArg Prod.snd hx
      have hdvd : a ∣ snf.bM.repr x i := by
        have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hxi
        simpa [Int.natCast_natAbs] using hh
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨c, ?_⟩
      apply snf.bM.ext_elem
      intro k
      have hk : k = i ∨ k = j := hcoords i k
      rcases hk with rfl | rfl
      · simp [hc, mul_comm]
      · simp [hxj, Ne.symm hij]
    · rintro ⟨c, rfl⟩
      have ha0 : (a : ZMod a.natAbs) = 0 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        simp
      simp [q, Ne.symm hij, ha0]
  have hsurj : Function.Surjective q := by
    rintro ⟨z, r⟩
    obtain ⟨w, rfl⟩ := ZMod.intCast_surjective r
    refine ⟨z • snf.bM j + w • snf.bM i, ?_⟩
    simp [q, hij, Ne.symm hij]
  refine ⟨a.natAbs, Int.natAbs_pos.mpr ha, ?_⟩
  rw [← hker]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective q hsurj⟩

end ComplexGeometry
