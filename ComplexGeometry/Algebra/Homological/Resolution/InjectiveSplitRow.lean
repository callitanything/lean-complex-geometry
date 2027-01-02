module

public import ComplexGeometry.Algebra.Homological.Resolution.InjectiveRows
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

/-!
# Injective objects given by split short complexes
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ComplexGeometry

universe v u v' u'

namespace InjectiveHorseshoe

variable {C : Type u} [Category.{v} C] [Abelian C] {S : ShortComplex C}

/-- A split sequence with injective ends is itself injective in the
abelian category of short complexes, including against nonsplit sources. -/
theorem injective_of_splitting (s : S.Splitting) [Injective S.X₁] [Injective S.X₃] :
    Injective S := by
  constructor
  intro A B a i hi
  have : Mono i.τ₂ := inferInstanceAs (Mono (π₂.map i))
  have : Mono i.τ₃ := inferInstanceAs (Mono (π₃.map i))
  obtain ⟨u,hu⟩ := Injective.factors (a.τ₂ ≫ s.r) i.τ₂
  obtain ⟨v,hv⟩ := Injective.factors a.τ₃ i.τ₃
  let b : B ⟶ S := ShortComplex.homMk (B.f ≫ u) (u ≫ S.f + B.g ≫ v ≫ s.s) v
    (by simp [Preadditive.comp_add]) (by simp [Preadditive.add_comp])
  refine ⟨b,ShortComplex.hom_ext _ _ ?_ ?_ hv⟩
  · change i.τ₁ ≫ B.f ≫ u = a.τ₁
    rw [i.comm₁₂_assoc,hu,← a.comm₁₂_assoc,s.f_r,Category.comp_id]
  · change i.τ₂ ≫ (u ≫ S.f + B.g ≫ v ≫ s.s) = a.τ₂
    rw [Preadditive.comp_add,← Category.assoc,hu,Category.assoc,i.comm₂₃_assoc,
      ← Category.assoc i.τ₃,hv,← a.comm₂₃_assoc,← Preadditive.comp_add,s.id,Category.comp_id]

theorem injective_splitRow [EnoughInjectives C] (T : ShortComplex C) :
    Injective (splitRow T) := by
  have : Injective (splitRow T).X₁ := Injective.injective_under T.X₁
  have : Injective (splitRow T).X₃ := Injective.injective_under T.X₃
  exact injective_of_splitting (splitting T)

end InjectiveHorseshoe

end ComplexGeometry
