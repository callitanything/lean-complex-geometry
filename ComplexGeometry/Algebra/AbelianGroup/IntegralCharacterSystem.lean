module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Spanning characters with torsion-free values by integral ones
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

/-- A choice of integral characters works simultaneously for all characters
with values in a fixed torsion-free abelian group. The size is the rank of the torsion-free quotient. -/
theorem exists_integral_character_system (G : Type*) [AddCommGroup G]
    [m : Module ℤ G] [Module.Finite ℤ G] (B : Type*) [AddCommGroup B]
    [Module.IsTorsionFree ℤ B] :
    ∃ z : Fin (finrank ℤ G) → (G →+ ℤ), ∀ f : G →+ B,
      ∃ c : Fin (finrank ℤ G) → (ℤ →ₗ[ℤ] B), ∀ x, f x = ∑ i, c i (z i x) := by
  cases Subsingleton.elim (AddCommGroup.toIntModule G) m
  let T := Submodule.torsion ℤ G
  let Q := G ⧸ T
  let : Module.Finite ℤ Q := Module.Finite.quotient ℤ _
  have hQ : finrank ℤ Q = finrank ℤ G := finrank_quotient_eq_of_le_torsion le_rfl
  let e := finBasisOfFinrankEq ℤ Q hQ
  refine ⟨fun i ↦ ((e.coord i).comp T.mkQ).toAddMonoidHom,fun f ↦ ?_⟩
  let l := f.toIntLinearMap
  have hk : T ≤ LinearMap.ker l := by
    intro x hx
    obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff (R := ℤ) x).mp hx
    change (a : ℤ) • x = 0 at ha
    have ha0 : (a : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a.property
    have he : (a : ℤ) • l x = 0 := by simpa only [map_smul,map_zero] using congrArg l ha
    exact (smul_eq_zero.mp he).resolve_left ha0
  let u := T.liftQ l hk
  refine ⟨fun i ↦ LinearMap.toSpanSingleton ℤ B (u (e i)),?_⟩
  intro x
  change u (T.mkQ x) = ∑ i, e.repr (T.mkQ x) i • u (e i)
  simpa only [map_sum,map_smul] using (congrArg u (e.sum_repr (T.mkQ x))).symm

end ComplexGeometry
