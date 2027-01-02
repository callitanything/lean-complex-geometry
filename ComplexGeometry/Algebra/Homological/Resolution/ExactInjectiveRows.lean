module

public import ComplexGeometry.Algebra.Homological.Resolution.InjectiveRows
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

/-!
# Exactness of the complex of split injective rows
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ComplexGeometry

universe v u

namespace InjectiveHorseshoe

variable {C : Type u} [Category.{v} C] [Abelian C]

private theorem exact_post {A B D P : C} (f : A ⟶ B) (g : B ⟶ D) (w : f ≫ g = 0)
    (h : (ShortComplex.mk f g w).Exact) (i : D ⟶ P) [Mono i] :
    (ShortComplex.mk f (g ≫ i) (by rw [← Category.assoc,w,zero_comp])).Exact := by
  let φ : ShortComplex.mk f g w ⟶ ShortComplex.mk f (g ≫ i)
      (by rw [← Category.assoc,w,zero_comp]) :=
    ShortComplex.homMk (𝟙 _) (𝟙 _) i (by simp) (by simp)
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 A))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 B))
  have : Mono φ.τ₃ := inferInstanceAs (Mono i)
  exact (exact_iff_of_epi_of_isIso_of_mono φ).mp h

private theorem exact_pre {A B D P : C} (f : A ⟶ B) (g : B ⟶ D) (w : f ≫ g = 0)
    (h : (ShortComplex.mk f g w).Exact) (u : P ⟶ A) [Epi u] :
    (ShortComplex.mk (u ≫ f) g (by rw [Category.assoc,w,comp_zero])).Exact := by
  let φ : ShortComplex.mk (u ≫ f) g (by rw [Category.assoc,w,comp_zero]) ⟶
      ShortComplex.mk f g w :=
    ShortComplex.homMk u (𝟙 _) (𝟙 _) (by simp) (by simp)
  have : Epi φ.τ₁ := inferInstanceAs (Epi u)
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 B))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 D))
  exact (exact_iff_of_epi_of_isIso_of_mono φ).mpr h

variable [EnoughInjectives C] {S : ShortComplex C} (h : S.ShortExact)

theorem exact_inclusion (n : ℕ) :
    (ShortComplex.mk _ _ (inclusion_differential h n)).Exact := by
  have hz : (ShortComplex.mk _ _ (inclusion_project h n)).Exact :=
    ShortComplex.exact_cokernel _
  have := mono_inclusion (syzygies h (n+1)).property
  exact exact_post _ _ _ hz (inclusion (syzygies h (n+1)).property)

theorem exact_differential (n : ℕ) :
    (ShortComplex.mk _ _ (differential_differential h n)).Exact := by
  have : Epi (project h n) :=
    inferInstanceAs (Epi (cokernel.π (inclusion (syzygies h n).property)))
  exact exact_pre _ _ _ (exact_inclusion h (n+1)) (project h n)

def complex : CochainComplex (ShortComplex C) ℕ :=
  CochainComplex.of (term h) (differential h) (differential_differential h)

theorem complex_d (n : ℕ) : (complex h).d n (n+1) = differential h n :=
  CochainComplex.of_d _ _ _

end InjectiveHorseshoe

end ComplexGeometry
