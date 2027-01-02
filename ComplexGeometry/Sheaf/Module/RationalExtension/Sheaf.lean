module

public import ComplexGeometry.Sheaf.Module.RationalExtension.Restriction
public import ComplexGeometry.Sheaf.Canonical.PowerModule
public import ComplexGeometry.Sheaf.Module.RationalExtension.Action

/-!
# The locally triangular sheaf over the holomorphic structure sheaf
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RationalExtension

open CategoryTheory Opposite

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}

variable (E)

/-- Fixed-frame holomorphicity is a local condition on the stored pairs. -/
def predicate : TopCat.LocalPredicate (fun _ : TopCat.of X ↦ ℂ × ℂ) where
  pred {V} s := s ∈ T.sections E V
  res {V U} i s hs := (T.restrictSections (E := E) i.le ⟨s,hs⟩).property
  locality := by
    intro V s h
    apply T.mem_sections_of_locally
    intro p
    obtain ⟨U,hp,e,hu⟩ := h p
    exact ⟨U,hp,e.le,hu⟩

def presheaf : TopCat.Presheaf (ModuleCat.{0} ℂ) (TopCat.of X) where
  obj U := ModuleCat.of ℂ (T.sections E (unop U))
  map i := ModuleCat.ofHom (T.restrictSections i.unop.le)
  map_id := by
    intro U
    ext s p <;> rfl
  map_comp := by
    intro U V W i j
    ext s p <;> rfl

theorem isSheaf_presheaf : (T.presheaf E).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget _) _).mpr
  exact TopCat.subpresheafToTypes.isSheaf (T.predicate E)

/-- The sheaf of modules associated to the upper triangular transitions. -/
def moduleSheaf : SheafOfModules.{0} (holomorphicStructureSheaf E X) :=
  modulesOfVectorSheaf _ ⟨T.presheaf E,T.isSheaf_presheaf E⟩
    (act := fun V ↦ T.sectionsModule (E := E) (V := unop V))
    (fun ⦃_ _⦄ _ _ _ ↦ rfl)

end ComplexGeometry.RationalExtension
