module

public import TauCeti.Algebra.Homology.Monoidal.Cup

/-!
# Simultaneous change of both cochain values and the product
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory HomologicalComplex
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
open TauCeti.ChainComplex

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  {A B E : ChainComplex C ℕ} [A.HasTensor B] {M N P M' N' P' : C}
  {k : Type*} [CommRing k] [Linear k C] [MonoidalLinear k C]
  (D : E ⟶ HomologicalComplex.tensorObj A B)
  (μ : M ⊗ N ⟶ P) (ν : M' ⊗ N' ⟶ P')
  (f : M ⟶ M') (g : N ⟶ N') (l : P ⟶ P') (he : (f ⊗ₘ g) ≫ ν = μ ≫ l)

include he

private theorem tensor_values (p q n : ℕ) (h : p + q = n)
    (a : A.X p ⟶ M) (b : B.X q ⟶ N) :
    tensorCochain ν (a ≫ f) (b ≫ g) n = tensorCochain μ a b n ≫ l := by
  refine mapBifunctor.hom_ext fun i j (hij : i + j = n) ↦ ?_
  by_cases hi : i = p
  · subst i
    obtain rfl : j = q := Nat.add_left_cancel (hij.trans h.symm)
    rw [ιTensorObj_tensorCochain,ιTensorObj_tensorCochain_assoc,
      ← tensorHom_comp_tensorHom_assoc,he]
  · rw [ιTensorObj_tensorCochain_of_ne_left _ _ _ hij hi,
      ιTensorObj_tensorCochain_of_ne_left_assoc _ _ _ hij hi,Limits.zero_comp]

/-- A commuting square of coefficient pairings induces the corresponding
identity on the cohomology of the dual complexes. -/
theorem cup_change_values
    (p q n : ℕ) (h : p + q = n)
    (a : (A.linearYonedaObj k M).homology p) (b : (B.linearYonedaObj k N).homology q) :
    cup k D ν p q n h (homologyMap (A.linearYonedaObjMap k f) p a)
      (homologyMap (B.linearYonedaObjMap k g) q b) =
    homologyMap (E.linearYonedaObjMap k l) n (cup k D μ p q n h a b) := by
  obtain ⟨u,rfl⟩ := (A.linearYonedaObj k M).moduleCat_homologyπ_surjective p a
  obtain ⟨v,rfl⟩ := (B.linearYonedaObj k N).moduleCat_homologyπ_surjective q b
  rw [A.homologyMap_linearYonedaObjMap_homologyπ_apply k,
    B.homologyMap_linearYonedaObjMap_homologyπ_apply k,cup_homologyπ,cup_homologyπ,
    E.homologyMap_linearYonedaObjMap_homologyπ_apply k]
  congr 1
  apply (E.linearYonedaObj k P').moduleCat_iCycles_injective
  rw [E.iCycles_cyclesMap_linearYonedaObjMap_apply k,iCycles_cupCycles,iCycles_cupCycles,
    A.iCycles_cyclesMap_linearYonedaObjMap_apply k,B.iCycles_cyclesMap_linearYonedaObjMap_apply k,
    cupCochain_apply,cupCochain_apply,Category.assoc,tensor_values μ ν f g l he p q n h]

end ComplexGeometry.Singular
