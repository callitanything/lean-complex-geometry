module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

/-!
# Comparison with the first injective embedding
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ComplexGeometry

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
  {S T : ShortComplex C} (h : S.ShortExact)

include h in
/-- Extend a map of the left terms to a morphism of rows when the
middle object of the target is injective. -/
theorem exists_rowMap_of_injective [Injective T.X₂] (a : S.X₁ ⟶ T.X₁) :
    ∃ φ : S ⟶ T, φ.τ₁ = a := by
  have := h.mono_f
  have := h.epi_g
  obtain ⟨b,hb⟩ := Injective.factors (a ≫ T.f) S.f
  have hw : S.f ≫ b ≫ T.g = 0 := by rw [← Category.assoc,hb,Category.assoc,T.zero,comp_zero]
  exact ⟨ShortComplex.homMk a b (h.exact.desc _ hw) hb.symm (h.exact.g_desc _ hw).symm,rfl⟩

/-- The first short exact sequence from the chosen injective embedding. -/
abbrev injectiveSequence [EnoughInjectives C] (X : C) :=
  ShortComplex.cokernelSequence (Injective.ι X)

theorem shortExact_injectiveSequence [EnoughInjectives C] (X : C) :
    (injectiveSequence X).ShortExact :=
  ShortExact.mk' (cokernelSequence_exact _) (inferInstanceAs (Mono (Injective.ι X))) inferInstance

theorem injective_injectiveSequence [EnoughInjectives C] (X : C) :
    Injective (injectiveSequence X).X₂ :=
  Injective.injective_under X

end ComplexGeometry
