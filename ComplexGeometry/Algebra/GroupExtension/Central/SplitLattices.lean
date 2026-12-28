module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Abelian extensions of two lattice groups of complex lines
-/

public section

open Function Module

namespace ComplexGeometry

theorem equiv_four_of_commutative_lattice_extension
    {G : Type*} [Group G] {B F : Submodule ℤ ℂ}
    [DiscreteTopology B] [DiscreteTopology F] [IsZLattice ℝ B] [IsZLattice ℝ F]
    (i : Multiplicative F →* G) (hi : Injective i)
    (p : G →* Multiplicative B) (hp : Surjective p) (he : p.ker = i.range)
    (hc : IsMulCommutative G) :
    Nonempty (G ≃* Multiplicative (Fin 4 → ℤ)) := by
  classical
  let : CommGroup G := { ‹Group G› with mul_comm := isMulCommutative_iff.mp hc }
  let : Module.Free ℤ B := ZLattice.module_free ℝ B
  let : Module.Free ℤ F := ZLattice.module_free ℝ F
  let : Module.Finite ℤ B := ZLattice.module_finite ℝ B
  let : Module.Finite ℤ F := ZLattice.module_finite ℝ F
  let q : Additive G →ₗ[ℤ] B := p.toAdditiveLeft.toIntLinearMap
  let k : F →ₗ[ℤ] Additive G := i.toAdditiveRight.toIntLinearMap
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hp
  have hs' (b : B) : q (s b) = b := by
    have h := LinearMap.congr_fun hs b
    exact h
  let t : F × B →ₗ[ℤ] Additive G := k.comp (LinearMap.fst ℤ F B) + s.comp (LinearMap.snd ℤ F B)
  have hk : Function.Injective k := hi
  have hqk (f : F) : q (k f) = 0 := by
    have hh : i (Multiplicative.ofAdd f) ∈ p.ker := by
      rw [he]
      exact ⟨Multiplicative.ofAdd f, rfl⟩
    exact hh
  have ht : Function.Bijective t := by
    constructor
    · intro ⟨f, b⟩ ⟨f', b'⟩ heq
      have hb : b = b' := by
        have hh := congrArg q heq
        simpa [t, hqk, hs'] using hh
      subst b'
      have hf : f = f' := hk (by simpa [t] using heq)
      subst f'
      rfl
    · intro g
      have hker : Multiplicative.ofAdd (g - s (q g)) ∈ p.ker := by
        change q (g - s (q g)) = 0
        simp [hs']
      rw [he] at hker
      obtain ⟨f, hf⟩ := hker
      refine ⟨(f.toAdd, q g), ?_⟩
      change k f.toAdd + s (q g) = g
      have hf' : k f.toAdd = g - s (q g) := hf
      rw [hf', sub_add_cancel]
  let e := LinearEquiv.ofBijective t ht
  have hr : finrank ℤ (F × B) = 4 := by
    rw [Module.finrank_prod, ZLattice.rank ℝ F, ZLattice.rank ℝ B, Complex.finrank_real_complex]
  let v := finBasisOfFinrankEq ℤ (F × B) hr
  exact ⟨AddEquiv.toMultiplicative (e.symm.trans v.equivFun).toAddEquiv⟩

end ComplexGeometry
