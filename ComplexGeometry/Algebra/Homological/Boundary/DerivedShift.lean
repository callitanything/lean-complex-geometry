module

import ComplexGeometry.Algebra.Homological.Boundary.DerivedExact
public import ComplexGeometry.Algebra.Homological.Boundary.DerivedConnecting

/-!
# Dimension shifting for right derived functors
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ComplexGeometry

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {S : ShortComplex C} (h : S.ShortExact)
  {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]
  [CategoryTheory.Injective S.X₂]

theorem isIso_rightDerivedδ_succ (q : ℕ) : IsIso (rightDerivedδ h F (q+1)) := by
  have hm : Mono (rightDerivedδ h F (q+1)) :=
    (rightDerivedMap_exact_δ h F (q+1)).mono_g
      ((F.isZero_rightDerived_obj_injective_succ q S.X₂).eq_of_src _ _)
  have he : Epi (rightDerivedδ h F (q+1)) :=
    (rightDerivedδ_exact h F (q+1)).epi_f
      ((F.isZero_rightDerived_obj_injective_succ (q+1) S.X₂).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The connecting isomorphism when the middle object is injective. -/
def rightDerivedShift (q : ℕ) :
    (F.rightDerived (q+1)).obj S.X₃ ≅ (F.rightDerived (q+1+1)).obj S.X₁ :=
  letI := isIso_rightDerivedδ_succ h F q
  asIso (rightDerivedδ h F (q+1))

end ComplexGeometry
