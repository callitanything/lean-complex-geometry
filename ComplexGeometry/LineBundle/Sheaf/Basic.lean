module

public import ComplexGeometry.LineBundle.Frame.LocalFrame
public import ComplexGeometry.Sheaf.Canonical.PowerModule
public import ComplexGeometry.LineBundle.Section.Restriction
public import ComplexGeometry.LineBundle.Sheaf.Module

/-!
# Sheaves of sections of holomorphic line bundles

Restriction and gluing use the original preferred indices. The underlying
additive sheaf of the module is the one obtained from the vector spaces
of sections.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry.LineCocycle

universe u

variable {E ι : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (L : LineCocycle E M ι)

/-- A local condition on the scalar representatives. -/
def predicate : TopCat.LocalPredicate (fun _ : TopCat.of M ↦ ℂ) where
  pred {U} s := s ∈ L.sectionsOn U
  res {U V} i s hs := (L.restrictSections i.le ⟨s, hs⟩).property
  locality := by
    intro U f h
    apply L.mem_sectionsOn_of_locally
    intro x
    obtain ⟨V, hx, i, hi⟩ := h x
    exact ⟨V, hx, i.le, hi⟩

/-- Restriction maps on the spaces of sections. -/
def presheaf : TopCat.Presheaf (ModuleCat.{u} ℂ) (TopCat.of M) where
  obj U := ModuleCat.of ℂ (L.sectionsOn (unop U))
  map i := ModuleCat.ofHom (L.restrictSections i.unop.le)
  map_id := by
    intro U
    ext s x
    rfl
  map_comp := by
    intro U V W i j
    ext s x
    rfl

theorem isSheaf_presheaf : L.presheaf.IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget _) _).mpr
  exact TopCat.subpresheafToTypes.isSheaf L.predicate

/-- The sheaf of complex vector spaces of holomorphic sections. -/
def sheaf : TopCat.Sheaf (ModuleCat.{u} ℂ) (TopCat.of M) := ⟨L.presheaf, L.isSheaf_presheaf⟩

theorem existsUnique_gluing {α : Type*} (U : α → Opens M) (s : ∀ i, L.sectionsOn (U i))
    (h : ∀ i j, L.restrictSections (inf_le_left : U i ⊓ U j ≤ U i) (s i) =
      L.restrictSections (inf_le_right : U i ⊓ U j ≤ U j) (s j)) :
    ∃! t : L.sectionsOn (iSup U), ∀ i, L.restrictSections (le_iSup U i) t = s i := by
  have hc : TopCat.Presheaf.IsCompatible L.sheaf.obj U s := h
  exact L.sheaf.existsUnique_gluing U s hc

/-- Compare global sections with sections over the top open. -/
def sectionsTopEquiv : L.sections ≃ₗ[ℂ] L.sectionsOn ⊤ :=
  LinearEquiv.ofBijective (L.toOpen ⊤) (by
    constructor
    · intro a b hab
      apply Subtype.ext
      funext x
      exact congrFun (congrArg Subtype.val hab) ⟨x, Opens.mem_top x⟩
    · intro s
      let f : M → ℂ := fun x ↦ s.val ⟨x, Opens.mem_top x⟩
      have hf : f ∈ L.sections := by
        apply L.mem_sections_of_locally
        intro x
        refine ⟨⊤, Opens.mem_top x, ?_⟩
        exact s.property
      refine ⟨⟨f, hf⟩, ?_⟩
      apply Subtype.ext
      rfl
  )

@[simp]
theorem sectionsTopEquiv_apply (s : L.sections) (x : (⊤ : Opens M)) :
    (L.sectionsTopEquiv s).val x = s.val x.val := by
  rfl

/-- The same sections with their local structure-sheaf action. -/
def moduleSheaf {M : Type} [TopologicalSpace M] [ChartedSpace E M] (L : LineCocycle E M ι) :
    SheafOfModules.{0} (holomorphicStructureSheaf E M) :=
  modulesOfVectorSheaf _ L.sheaf
    (act := fun U ↦ (L.restrict (unop U)).sectionsModule)
    (fun ⦃_ _⦄ i g s ↦ L.restrictSections_smul i.unop.le g s)

end ComplexGeometry.LineCocycle
