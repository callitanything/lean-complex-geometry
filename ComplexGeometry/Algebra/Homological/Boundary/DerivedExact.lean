module

public import ComplexGeometry.Algebra.Homological.Boundary.DerivedConnecting

/-!
# The exact sequence of right derived functors
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ComplexGeometry

universe v u v' u'

open InjectiveHorseshoe

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {S : ShortComplex C} (h : S.ShortExact)
  {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive] (q : ℕ)

theorem rightDerivedMap_comp_δ :
    (F.rightDerived q).map S.g ≫ rightDerivedδ h F q = 0 := by
  rw [← cancel_mono (firstIso h F (q+1)).hom,Category.assoc,← rightDerivedδ_comm,
    ← Category.assoc,← last_comm,Category.assoc,
    (mapped_shortExact h F).comp_δ q (q+1) rfl,comp_zero,zero_comp]

theorem rightDerivedδ_comp_map :
    rightDerivedδ h F q ≫ (F.rightDerived (q+1)).map S.f = 0 := by
  rw [← cancel_mono (middleIso h F (q+1)).hom,Category.assoc,← first_comm,
    ← Category.assoc,← rightDerivedδ_comm,Category.assoc,
    (mapped_shortExact h F).δ_comp q (q+1) rfl,comp_zero,zero_comp]

include h in
theorem rightDerivedMap_comp_map :
    (F.rightDerived q).map S.f ≫ (F.rightDerived q).map S.g = 0 := by
  rw [← cancel_mono (lastIso h F q).hom,Category.assoc,← last_comm,
    ← Category.assoc,← first_comm,Category.assoc,← HomologicalComplex.homologyMap_comp,
    (mapped h F).zero,HomologicalComplex.homologyMap_zero,comp_zero,zero_comp]

theorem rightDerivedMap_exact :
    (ShortComplex.mk _ _ (rightDerivedMap_comp_map h F q)).Exact := by
  have he := (mapped_shortExact h F).homology_exact₂ q
  exact (exact_iff_of_iso (ShortComplex.isoMk (firstIso h F q) (middleIso h F q)
    (lastIso h F q) (first_comm h F q) (last_comm h F q))).mpr he

theorem rightDerivedMap_exact_δ :
    (ShortComplex.mk _ _ (rightDerivedMap_comp_δ h F q)).Exact := by
  have he := (mapped_shortExact h F).homology_exact₃ q (q+1) rfl
  exact (exact_iff_of_iso (ShortComplex.isoMk (middleIso h F q) (lastIso h F q)
    (firstIso h F (q+1)) (last_comm h F q) (rightDerivedδ_comm h F q))).mpr he

theorem rightDerivedδ_exact :
    (ShortComplex.mk _ _ (rightDerivedδ_comp_map h F q)).Exact := by
  have he := (mapped_shortExact h F).homology_exact₁ q (q+1) rfl
  exact (exact_iff_of_iso (ShortComplex.isoMk (lastIso h F q) (firstIso h F (q+1))
    (middleIso h F (q+1)) (rightDerivedδ_comm h F q) (first_comm h F (q+1)))).mpr he

end ComplexGeometry
