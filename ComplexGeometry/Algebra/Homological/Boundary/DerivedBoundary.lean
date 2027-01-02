module

import ComplexGeometry.Algebra.Homological.Boundary.DerivedExact
public import ComplexGeometry.Algebra.Homological.Boundary.DerivedConnecting

/-!
# The first connecting map with underived source
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ComplexGeometry

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {S : ShortComplex C} (h : S.ShortExact)
  {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F]

/-- The boundary on the original left exact functor. -/
def rightDerivedBoundary : F.obj S.X₃ ⟶ (F.rightDerived 1).obj S.X₁ :=
  F.rightDerivedZeroIsoSelf.inv.app S.X₃ ≫ rightDerivedδ h F 0

theorem map_comp_rightDerivedBoundary :
    F.map S.g ≫ rightDerivedBoundary h F = 0 := by
  rw [rightDerivedBoundary, ← Category.assoc, F.rightDerivedZeroIsoSelf.inv.naturality,
    Category.assoc, rightDerivedMap_comp_δ, comp_zero]

theorem rightDerivedBoundary_comp_map :
    rightDerivedBoundary h F ≫ (F.rightDerived 1).map S.f = 0 := by
  rw [rightDerivedBoundary, Category.assoc]
  change _ ≫ rightDerivedδ h F 0 ≫ (F.rightDerived (0+1)).map S.f = _
  rw [rightDerivedδ_comp_map, comp_zero]

theorem map_exact_rightDerivedBoundary :
    (ShortComplex.mk _ _ (map_comp_rightDerivedBoundary h F)).Exact := by
  let e := F.rightDerivedZeroIsoSelf
  let φ : ShortComplex.mk _ _ (map_comp_rightDerivedBoundary h F) ≅
      ShortComplex.mk _ _ (rightDerivedMap_comp_δ h F 0) :=
    ShortComplex.isoMk (e.symm.app S.X₂) (e.symm.app S.X₃)
      (Iso.refl _) (e.inv.naturality S.g).symm (by simp [rightDerivedBoundary,e])
  exact (exact_iff_of_iso φ).mpr (rightDerivedMap_exact_δ h F 0)

theorem rightDerivedBoundary_exact_map :
    (ShortComplex.mk _ _ (rightDerivedBoundary_comp_map h F)).Exact := by
  let φ : ShortComplex.mk _ _ (rightDerivedBoundary_comp_map h F) ≅
      ShortComplex.mk _ _ (rightDerivedδ_comp_map h F 0) :=
    ShortComplex.isoMk (F.rightDerivedZeroIsoSelf.symm.app S.X₃)
      (Iso.refl _) (Iso.refl _) (by simp [rightDerivedBoundary]) (by simp)
  exact (exact_iff_of_iso φ).mpr (rightDerivedδ_exact h F 0)

theorem epi_rightDerivedBoundary_iff :
    Epi (rightDerivedBoundary h F) ↔ (F.rightDerived 1).map S.f = 0 := by
  constructor
  · intro he
    rw [← cancel_epi (rightDerivedBoundary h F), rightDerivedBoundary_comp_map, comp_zero]
  · exact (rightDerivedBoundary_exact_map h F).epi_f

theorem epi_rightDerivedBoundary_of_isZero (hz : IsZero ((F.rightDerived 1).obj S.X₂)) :
    Epi (rightDerivedBoundary h F) :=
  (epi_rightDerivedBoundary_iff h F).mpr (hz.eq_of_tgt _ _)

end ComplexGeometry
