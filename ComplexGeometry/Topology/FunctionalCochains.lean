module

public import ANNS.ChapterI.ChainCohomology
public import TauCeti.Algebra.Homology.Kronecker

/-!
# The two models of the cohomology of integral chains

The comparison identifies morphisms of integral modules with linear
maps and takes a cocycle to its own class modulo coboundaries. Neither
finite generation nor divisibility of the coefficients is needed.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace ComplexGeometry.Singular

open ANNS ANNS.ChainCohomology

attribute [local instance 2000] ModuleCat.instLinear

universe u

variable (K : ChainComplex (ModuleCat.{u} ℤ) ℕ) (A : Type u) [AddCommGroup A] (n : ℕ)

/-- A cocycle is a functional annihilating the incoming boundaries. -/
def cocycleFunctional :
    (K.linearYonedaObj ℤ (ModuleCat.of.{u} ℤ A)).cycles n ≃ₗ[ℤ]
      (DualHomology.precomp (M := A) (K.sc n).f.hom).ker := by
  let C := K.linearYonedaObj ℤ (ModuleCat.of.{u} ℤ A)
  let e : C.X n ≃ₗ[ℤ] (K.X n →ₗ[ℤ] A) := ModuleCat.homLinearEquiv
  have he : Submodule.map e.toLinearMap (C.sc n).g.hom.ker =
      (DualHomology.precomp (M := A) (K.sc n).f.hom).ker := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      change (K.sc n).f ≫ w = 0 at hw
      change w.hom.comp (K.sc n).f.hom = 0
      exact congrArg (fun q : (K.sc n).X₁ ⟶ ModuleCat.of ℤ A ↦ q.hom) hw
    · intro hv
      refine ⟨e.symm v, ?_, by simp⟩
      change (K.sc n).f ≫ ModuleCat.ofHom v = 0
      apply ModuleCat.hom_ext
      exact hv
  exact ((C.sc n).moduleCatCyclesIso.toLinearEquiv).trans
    (e.ofSubmodules _ _ he)

theorem cocycleFunctional_apply (φ : (K.linearYonedaObj ℤ (ModuleCat.of.{u} ℤ A)).cycles n) :
    (cocycleFunctional K A n φ).val =
      ((K.linearYonedaObj ℤ (ModuleCat.of.{u} ℤ A)).iCycles n φ).hom := by
  have h := ConcreteCategory.congr_hom
    (((K.linearYonedaObj ℤ (ModuleCat.of.{u} ℤ A)).sc n).moduleCatCyclesIso_hom_i) φ
  exact congrArg (fun q ↦ q.hom) h

/-- The quotient comparison retains integral coefficients, also in degree zero. -/
def cohomologyEquivQuotient :
    (K.linearYonedaObj ℤ (ModuleCat.of.{u} ℤ A)).homology n ≃ₗ[ℤ] cohomology K A n := by
  let C := K.linearYonedaObj ℤ (ModuleCat.of.{u} ℤ A)
  let S := C.sc n
  let e : S.g.hom.ker ≃ₗ[ℤ] (DualHomology.precomp (M := A) (K.sc n).f.hom).ker :=
    S.moduleCatCyclesIso.symm.toLinearEquiv.trans (cocycleFunctional K A n)
  have he (v : S.g.hom.ker) : (e v).val = v.val.hom := by
    rw [show e v = cocycleFunctional K A n (S.moduleCatCyclesIso.inv v) from rfl,
      cocycleFunctional_apply]
    have h := ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles v
    exact congrArg (fun q ↦ q.hom) h
  have hr : Submodule.map e.toLinearMap S.moduleCatToCycles.range =
      (DualHomology.dualToCycles (M := A) (K.sc n).f.hom (K.sc n).g.hom
        (boundary_comp K n)).range := by
    ext z
    constructor
    · rintro ⟨v, ⟨w, rfl⟩, rfl⟩
      refine ⟨w.hom, ?_⟩
      apply Subtype.ext
      change _ = (e (S.moduleCatToCycles w)).val
      rw [he]
      rfl
    · rintro ⟨w, rfl⟩
      refine ⟨S.moduleCatToCycles (ModuleCat.ofHom w), ⟨_, rfl⟩, ?_⟩
      apply Subtype.ext
      change (e (S.moduleCatToCycles (ModuleCat.ofHom w))).val = _
      rw [he]
      rfl
  exact S.moduleCatHomologyIso.toLinearEquiv.trans
    (Submodule.Quotient.equiv _ _ e hr)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem cohomologyEquivQuotient_homologyπ (φ : (K.linearYonedaObj ℤ (ModuleCat.of.{u} ℤ A)).cycles n) :
    cohomologyEquivQuotient K A n
        ((K.linearYonedaObj ℤ (ModuleCat.of.{u} ℤ A)).homologyπ n φ) =
      (DualHomology.dualToCycles (M := A) (K.sc n).f.hom (K.sc n).g.hom
        (boundary_comp K n)).range.mkQ (cocycleFunctional K A n φ) := by
  have h := ConcreteCategory.congr_hom
    (((K.linearYonedaObj ℤ (ModuleCat.of.{u} ℤ A)).sc n).π_moduleCatCyclesIso_hom) φ
  simp only [ModuleCat.comp_apply] at h
  let C := K.linearYonedaObj ℤ (ModuleCat.of.{u} ℤ A)
  let S := C.sc n
  change S.moduleCatHomologyIso.toLinearEquiv (C.homologyπ n φ) =
    S.moduleCatToCycles.range.mkQ (S.moduleCatCyclesIso.toLinearEquiv φ) at h
  simp only [cohomologyEquivQuotient, LinearEquiv.trans_apply]
  change (Submodule.Quotient.equiv S.moduleCatToCycles.range _ _ _)
    (S.moduleCatHomologyIso.toLinearEquiv (C.homologyπ n φ)) = _
  rw [h]
  simp only [Submodule.Quotient.equiv_apply]
  change Submodule.Quotient.mk (cocycleFunctional K A n
    (S.moduleCatCyclesIso.symm.toLinearEquiv (S.moduleCatCyclesIso.toLinearEquiv φ))) = _
  have hc : S.moduleCatCyclesIso.symm.toLinearEquiv (S.moduleCatCyclesIso.toLinearEquiv φ) = φ := by
    exact S.moduleCatCyclesIso.toLinearEquiv.symm_apply_apply φ
  rw [hc]
  rfl

end ComplexGeometry.Singular
