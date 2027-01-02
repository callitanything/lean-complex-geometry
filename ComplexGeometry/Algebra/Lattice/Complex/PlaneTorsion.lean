module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Torsion of the quotient by a planar lattice
-/

public section

namespace ComplexGeometry

theorem card_torsion_plane (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
    (n : ℕ) (hn : 0 < n) : Nat.card {x : ℂ ⧸ L // n • x = 0} = n ^ 2 := by
  classical
  let : Module.Free ℤ L := ZLattice.module_free ℝ L
  let : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let b := Module.finBasisOfFinrankEq ℤ L
    (show Module.finrank ℤ L = 2 by rw [ZLattice.rank ℝ L, Complex.finrank_real_complex])
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let T : AddSubgroup (ℂ ⧸ L) := (nsmulAddMonoidHom (α := ℂ ⧸ L) n).ker
  let d : L →ₗ[ℤ] ℂ := (LinearMap.mulLeft ℤ (n : ℂ)⁻¹).comp L.subtype
  let q : L →+ T :=
    { toFun := fun v ↦ ⟨L.mkQ (d v), by
        change n • L.mkQ (d v) = 0
        rw [← map_nsmul]
        change (Submodule.Quotient.mk (n • d v) : ℂ ⧸ L) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        simp only [d, LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.coe_subtype,
          nsmul_eq_mul]
        simp [hnC]⟩
      map_zero' := by ext; simp [d]
      map_add' := by intro v w; ext; simp [d, mul_add] }
  let c : L →+ (Fin 2 → ZMod n) :=
    { toFun := fun v i ↦ (b.repr v i : ZMod n)
      map_zero' := by ext; simp
      map_add' := by intro v w; ext; simp }
  have hqsurj : Function.Surjective q := by
    intro t
    obtain ⟨z, hz⟩ := L.mkQ_surjective t.val
    have hmem : n • z ∈ L := by
      have ht : n • t.val = 0 := t.property
      rw [← hz, ← map_nsmul] at ht
      change (Submodule.Quotient.mk (n • z) : ℂ ⧸ L) = 0 at ht
      exact (Submodule.Quotient.mk_eq_zero L).mp ht
    refine ⟨⟨n • z, hmem⟩, ?_⟩
    apply Subtype.ext
    change L.mkQ ((n : ℂ)⁻¹ * (n • z)) = t.val
    rw [← hz]
    congr 1
    simp [nsmul_eq_mul, hnC]
  have hcsurj : Function.Surjective c := by
    intro z
    have hz (i : Fin 2) := ZMod.intCast_surjective (z i)
    choose k hk using hz
    refine ⟨b.equivFun.symm k, ?_⟩
    ext i
    change ((b.equivFun (b.equivFun.symm k) i : ℤ) : ZMod n) = z i
    rw [b.equivFun.apply_symm_apply]
    exact hk i
  have hker : q.ker = c.ker := by
    ext v
    simp only [AddMonoidHom.mem_ker]
    have hq : q v = 0 ↔ ∃ w : L, n • w = v := by
      constructor
      · intro hv
        have hv' : L.mkQ (d v) = 0 := congrArg Subtype.val hv
        change (Submodule.Quotient.mk (d v) : ℂ ⧸ L) = 0 at hv'
        have hvL : d v ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hv'
        refine ⟨⟨d v, hvL⟩, Subtype.ext ?_⟩
        change n • d v = v.val
        simp [d, nsmul_eq_mul, hnC]
      · rintro ⟨w, rfl⟩
        apply Subtype.ext
        change L.mkQ (d (n • w)) = 0
        have hw : d (n • w) = w.val := by
          simp [d, nsmul_eq_mul, hnC, mul_comm, mul_left_comm]
        rw [hw]
        change (Submodule.Quotient.mk w.val : ℂ ⧸ L) = 0
        exact (Submodule.Quotient.mk_eq_zero L).mpr w.property
    have hc : c v = 0 ↔ ∃ w : L, n • w = v := by
      constructor
      · intro hv
        have hdiv : ∀ i, (n : ℤ) ∣ b.repr v i := by
          intro i
          have hh : (b.repr v i : ZMod n) = 0 := congrFun hv i
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
        choose k hk using hdiv
        refine ⟨b.equivFun.symm k, ?_⟩
        apply b.ext_elem
        intro i
        have he : b.repr (b.equivFun.symm k) i = k i := by
          change b.equivFun (b.equivFun.symm k) i = k i
          rw [b.equivFun.apply_symm_apply]
        simp only [map_nsmul, smul_apply, nsmul_eq_mul, he]
        exact (hk i).symm
      · rintro ⟨w, rfl⟩
        ext i
        change (b.repr (n • w) i : ZMod n) = 0
        simp
    exact hq.trans hc.symm
  have hcard : Nat.card T = n ^ 2 := by
    let eqv : T ≃+ (Fin 2 → ZMod n) :=
      (QuotientAddGroup.quotientKerEquivOfSurjective q hqsurj).symm.trans
        ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
          (QuotientAddGroup.quotientKerEquivOfSurjective c hcsurj))
    rw [Nat.card_congr eqv.toEquiv, Nat.card_pi]
    simp [Nat.card_zmod]
  exact hcard

end ComplexGeometry
