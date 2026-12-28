module

public import ComplexGeometry.LineBundle.Morphism.HomAction
public import ComplexGeometry.LineBundle.Sheaf.Basic

/-!
# The induced maps of sheaves of modules

The maps are linear over holomorphic functions on each open. The formulas
here allow one to work on sections without reducing a presheaf of modules.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory Opposite

variable {E ι κ ν : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ} {N : LineCocycle E M ν}

/-- The module sheaf map induced by a morphism of line bundles. -/
def Hom.moduleMap (a : L.Hom K) : L.moduleSheaf ⟶ K.moduleSheaf where
  val :=
    { app := fun U ↦
        show ModuleCat.of (HolomorphicFunction E (unop U : Opens M)) (L.sectionsOn (unop U)) ⟶
          ModuleCat.of (HolomorphicFunction E (unop U : Opens M)) (K.sectionsOn (unop U)) from
            ModuleCat.ofHom (a.mapOn (unop U))
      naturality := by
        intro U V i
        ext s
        exact (a.restrict_mapOn i.unop.le s).symm
    }

/-- The component of a map of the module sheaves on the open set `U`. -/
def moduleApp (f : L.moduleSheaf ⟶ K.moduleSheaf) (U : Opens M) :
    L.sectionsOn U →ₗ[HolomorphicFunction E U] K.sectionsOn U :=
  (f.val.app (op U)).hom

theorem restrict_moduleApp (f : L.moduleSheaf ⟶ K.moduleSheaf)
    {U V : Opens M} (h : U ≤ V) (s : L.sectionsOn V) :
    K.restrictSections h (moduleApp f V s) = moduleApp f U (L.restrictSections h s) := by
  have he := ConcreteCategory.congr_hom (f.val.naturality (homOfLE h).op) s
  exact he.symm

@[simp]
theorem moduleApp_moduleMap (a : L.Hom K) (U : Opens M) :
    moduleApp a.moduleMap U = a.mapOn U := by
  rfl

theorem moduleMap_ext {f g : L.moduleSheaf ⟶ K.moduleSheaf}
    (h : ∀ U (s : L.sectionsOn U), moduleApp f U s = moduleApp g U s) :
    f = g := by
  ext U s
  exact h (unop U) s

@[simp]
theorem moduleApp_id (L : LineCocycle E M ι) (U : Opens M) (s : L.sectionsOn U) :
    moduleApp (𝟙 L.moduleSheaf) U s = s := by
  rfl

theorem moduleApp_comp (f : L.moduleSheaf ⟶ K.moduleSheaf)
    (g : K.moduleSheaf ⟶ N.moduleSheaf) (U : Opens M) (s : L.sectionsOn U) :
    moduleApp (f ≫ g) U s = moduleApp g U (moduleApp f U s) := by
  rfl

@[simp]
theorem Hom.moduleMap_identity (L : LineCocycle E M ι) :
    (Hom.identity L).moduleMap = 𝟙 L.moduleSheaf := by
  apply moduleMap_ext
  intro U s
  exact Hom.mapOn_identity L U s

theorem Hom.moduleMap_comp (b : K.Hom N) (a : L.Hom K) :
    (b.comp a).moduleMap = a.moduleMap ≫ b.moduleMap := by
  apply moduleMap_ext
  intro U s
  exact Hom.mapOn_comp b a U s

end ComplexGeometry.LineCocycle
