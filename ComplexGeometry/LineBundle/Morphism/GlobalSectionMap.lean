module

public import ComplexGeometry.LineBundle.Stalk.LineStalk
public import ComplexGeometry.Sheaf.InverseImage.Germ.GermProduct
public import ComplexGeometry.Sheaf.Support.FiniteSupport

/-!
# The morphism from the trivial line determined by a global section
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer holomorphicGerms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {U V : Opens M} {x : M}
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

open scoped moduleStalk

namespace LineCocycle

variable (u : moduleCohomology A 0)

def globalSectionMapOn (U : Opens M) :
    (trivial E M).sectionsOn U →ₗ[HolomorphicFunction E U] A.val.obj (op U) :=
  (LinearMap.toSpanSingleton (HolomorphicFunction E U) (A.val.obj (op U))
    (rst A (show U ≤ ⊤ from le_top) (moduleCohomologyZero A u))).comp
      ((trivial E M).localCoeffEquiv (i := ()) (U := U) le_top).toLinearMap

theorem globalSectionMapOn_restrict (i : V ≤ U) (a : (trivial E M).sectionsOn U) :
    globalSectionMapOn u V ((trivial E M).restrictSections i a) =
      rst A i (globalSectionMapOn u U a) := by
  let K := trivial E M
  change K.localCoeffEquiv (i := ()) le_top (K.restrictSections i a) •
    rst A le_top (moduleCohomologyZero A u) =
    rst A i (K.localCoeffEquiv (i := ()) le_top a • rst A le_top (moduleCohomologyZero A u))
  rw [K.localCoeffEquiv_restrict i (show U ≤ K.domain () from le_top),
    restrict_section_smul,rst_rst]

def globalSectionMap : (trivial E M).moduleSheaf ⟶ A where
  val :=
    { app := fun U ↦
        show ModuleCat.of (HolomorphicFunction E U.unop) ((trivial E M).sectionsOn U.unop) ⟶
          ModuleCat.of (HolomorphicFunction E U.unop) (A.val.obj (op U.unop)) from
          ModuleCat.ofHom (globalSectionMapOn u U.unop)
      naturality := by
        intro U V i
        ext s
        exact globalSectionMapOn_restrict u i.unop.le s }

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem stalkEquiv_trivial (hx : x ∈ U) (a : (trivial E M).sectionsOn U) :
    (trivial E M).stalkEquiv x (moduleGerm (trivial E M).moduleSheaf hx a) =
      ofOpen E hx ((trivial E M).localCoeffEquiv (i := ()) le_top a) := by
  let K := trivial E M
  let g := K.localCoeffEquiv (i := ()) le_top a
  have hr : RepresentsCoeff (moduleGerm K.moduleSheaf hx a) (holomorphicGerms.extend g) := by
    refine ⟨U,hx,a,rfl,fun y ↦ ?_⟩
    exact (extend_apply g y.property).trans (K.localCoeffEquiv_apply (i := ()) le_top a y)
  exact hr.stalkCoeff_eq (contMDiffAt_extend g hx)

theorem moduleStalkMap_globalSectionMap (v : moduleStalk (trivial E M).moduleSheaf x) :
    moduleStalkMap x (globalSectionMap u) v =
      (trivial E M).stalkEquiv x v • cohomologyZeroGerm A x u := by
  obtain ⟨U,_,hx,a,rfl⟩ := exists_moduleGerm v (show x ∈ (⊤ : Opens M) from mem_univ x)
  rw [moduleStalkMap_germ,stalkEquiv_trivial hx a]
  have he : cohomologyZeroGerm A x u =
      moduleGerm A hx (rst A le_top (moduleCohomologyZero A u)) :=
    (moduleGerm_res (A := A) le_top hx _).symm
  rw [he,ofOpen_smul_moduleGerm]
  rfl

end LineCocycle

end ComplexGeometry
