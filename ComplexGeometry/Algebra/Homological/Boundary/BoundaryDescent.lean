module

public import ComplexGeometry.Algebra.Homological.Boundary.DerivedBoundary

/-!
# Descent along a surjective first boundary
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ComplexGeometry

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {S : ShortComplex C} (h : S.ShortExact)
  {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F]

variable {A : D} (g : F.obj S.X₃ ⟶ A) (hg : F.map S.g ≫ g = 0)
  [he : Epi (rightDerivedBoundary h F)]

/-- A map on the quotient term that kills lifts factors uniquely
through the connecting morphism whenever the latter is epic. -/
def rightDerivedBoundaryDesc : (F.rightDerived 1).obj S.X₁ ⟶ A := by
  let : Epi (ShortComplex.mk _ _ (map_comp_rightDerivedBoundary h F)).g := he
  exact (map_exact_rightDerivedBoundary h F).desc g hg

theorem rightDerivedBoundary_desc :
    rightDerivedBoundary h F ≫ rightDerivedBoundaryDesc h F g hg = g := by
  let : Epi (ShortComplex.mk _ _ (map_comp_rightDerivedBoundary h F)).g := he
  exact (map_exact_rightDerivedBoundary h F).g_desc g hg

theorem rightDerivedBoundaryDesc_unique (f : (F.rightDerived 1).obj S.X₁ ⟶ A)
    (hf : rightDerivedBoundary h F ≫ f = g) :
    f = rightDerivedBoundaryDesc h F g hg := by
  rw [← cancel_epi (rightDerivedBoundary h F), hf, rightDerivedBoundary_desc]

theorem rightDerivedBoundaryDesc_eq_zero_iff :
    rightDerivedBoundaryDesc h F g hg = 0 ↔ g = 0 := by
  rw [← cancel_epi (rightDerivedBoundary h F), rightDerivedBoundary_desc, comp_zero]

end ComplexGeometry
