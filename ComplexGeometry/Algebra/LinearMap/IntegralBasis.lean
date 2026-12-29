module

public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Localization.Module

/-!
# Rational bases adapted to a finitely generated integral submodule
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem exists_basis_of_integral_span (L : Submodule ℤ V) [Module.Finite ℤ L]
    (hL : Submodule.span ℚ (L : Set V) = ⊤) :
    ∃ (I : Type) (_ : Fintype I) (b : Basis I ℚ V), (∀ i, b i ∈ L) ∧
      ∀ v ∈ L, ∀ i, ∃ a : ℤ, b.repr v i = (a : ℚ) := by
  classical
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans_faithfulSMul ℤ ℚ V
  let e := Module.finBasis ℤ L
  let w := L.subtype ∘ e
  have hw : LinearIndependent ℤ w := e.linearIndependent.map' _ L.ker_subtype
  have hq : LinearIndependent ℚ w := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hw
  have hZ : Submodule.span ℤ (range w) = L := by
    unfold w
    rw [range_comp, Submodule.span_image, e.span_eq, Submodule.map_subtype_top]
  have hs : ⊤ ≤ Submodule.span ℚ (range w) := by
    rw [← hL]
    exact Submodule.span_le.mpr (by
      simpa only [hZ] using Submodule.span_subset_span ℤ ℚ (range w))
  let b := Basis.mk hq hs
  have hb (i) : b i = (e i).val := Basis.mk_apply _ _ _
  refine ⟨_,inferInstance,b,fun i ↦ hb i ▸ (e i).property,?_⟩
  intro v hv i
  let y : L := ⟨v,hv⟩
  have hv' : (∑ j, ((e.repr y j : ℤ) : ℚ) • b j) = v := by
    simp_rw [hb, Int.cast_smul_eq_zsmul]
    simpa only [map_sum, map_zsmul, Submodule.subtype_apply] using congrArg L.subtype (e.sum_repr y)
  refine ⟨e.repr y i, ?_⟩
  have h := congrArg (b.coord i) hv'
  simpa [map_sum, map_smul, Basis.coord_apply, Finsupp.single_apply] using h.symm

end ComplexGeometry
