module

import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
import ComplexGeometry.Sheaf.Module.Local.ModuleStalk
public import ComplexGeometry.LineBundle.Sheaf.FullFaithful

/-!
# Testing a line isomorphism after an epimorphism
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite

namespace LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E M)} (g : A ⟶ L.moduleSheaf)
  (f : L.moduleSheaf ⟶ K.moduleSheaf)

theorem isIso_iff_moduleScalar_ne_zero :
    IsIso f ↔ ∀ x, moduleScalar f x ≠ 0 := by
  constructor
  · intro h
    exact moduleScalar_ne_zero (asIso f)
  · intro h
    let e : L.Iso K := ⟨(homEquivModuleMap L K).symm f,h⟩
    have he : e.moduleIso.hom = f := (homEquivModuleMap L K).apply_symm_apply f
    rw [← he]
    infer_instance

theorem exists_ne_zero_app_of_epi [Epi g] (x : M) :
    ∃ (U : Opens M) (hx : x ∈ U) (u : A.val.obj (op U)),
      (show L.sectionsOn U from g.val.app (op U) u).val ⟨x,hx⟩ ≠ 0 := by
  let V := L.domain (L.indexAt x)
  have hx : x ∈ V := L.mem_domain x
  let s := L.localFrame (show V ≤ L.domain (L.indexAt x) from le_rfl)
  obtain ⟨v,hv⟩ := surjective_moduleStalkMap x g (moduleGerm L.moduleSheaf hx s)
  obtain ⟨W,_,hw,u,rfl⟩ := exists_moduleGerm v hx
  rw [moduleStalkMap_germ] at hv
  obtain ⟨T,ht,i,k,he⟩ := moduleGerm_eq hv
  refine ⟨W,hw,u,?_⟩
  have he' : (show L.sectionsOn W from g.val.app (op W) u).val ⟨x,hw⟩ = s.val ⟨x,hx⟩ :=
    congrArg (fun a : L.sectionsOn T ↦ a.val ⟨x,ht⟩) he
  exact he'.trans_ne (L.localFrame_ne_zero _ _)

/-- No global preimage of a frame is required. A local lift gives
the pointwise test, including when the source has higher rank. -/
theorem moduleScalar_ne_zero_iff_exists_app [Epi g] (x : M) :
    moduleScalar f x ≠ 0 ↔ ∃ (U : Opens M) (hx : x ∈ U) (u : A.val.obj (op U)),
      (show K.sectionsOn U from (g ≫ f).val.app (op U) u).val ⟨x,hx⟩ ≠ 0 := by
  constructor
  · intro h
    obtain ⟨U,hx,u,hu⟩ := exists_ne_zero_app_of_epi g x
    refine ⟨U,hx,u,?_⟩
    exact (moduleApp_apply f (g.val.app (op U) u) ⟨x,hx⟩).trans_ne (mul_ne_zero h hu)
  · rintro ⟨U,hx,u,hu⟩ h
    apply hu
    exact (moduleApp_apply f (g.val.app (op U) u) ⟨x,hx⟩).trans (by rw [h, zero_mul])

theorem isIso_iff_exists_ne_zero_app
    {P : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
    (φ : L.moduleSheaf ≅ P) (π : A ⟶ P) [Epi π] (ρ : P ⟶ K.moduleSheaf) :
    IsIso ρ ↔ ∀ x : M, ∃ (U : Opens M) (hx : x ∈ U) (u : A.val.obj (op U)),
      (show K.sectionsOn U from (π ≫ ρ).val.app (op U) u).val ⟨x,hx⟩ ≠ 0 := by
  have hi : IsIso ρ ↔ IsIso (φ.hom ≫ ρ) := by
    constructor
    · intro h
      infer_instance
    · intro h
      have : IsIso (φ.inv ≫ φ.hom ≫ ρ) := inferInstance
      simpa only [CategoryTheory.Iso.inv_hom_id_assoc] using this
  rw [hi, isIso_iff_moduleScalar_ne_zero]
  apply forall_congr'
  intro x
  rw [moduleScalar_ne_zero_iff_exists_app (π ≫ φ.inv)]
  simp only [Category.assoc, CategoryTheory.Iso.inv_hom_id_assoc]

theorem isIso_of_epi_line_map [Epi f] : IsIso f := by
  apply (isIso_iff_exists_ne_zero_app (CategoryTheory.Iso.refl _) (𝟙 _) f).mpr
  rw [Category.id_comp]
  exact exists_ne_zero_app_of_epi f

end LineCocycle

end ComplexGeometry
