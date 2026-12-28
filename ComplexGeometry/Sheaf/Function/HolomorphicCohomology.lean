module

public import ComplexGeometry.Sheaf.Cohomology.Basic
public import ANNS.ChapterII.CechBaseSingular

/-!
# Pullback on the cohomology of the holomorphic structure sheaf

Use the adjunction for abelian sheaves and the structure morphism of a
holomorphic map. The pullback on Ext commutes with complex scalars.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison

variable {E F : Type*} {M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N] {f : M → N}

variable (E M) in
/-- Holomorphic functions as an abelian sheaf. -/
abbrev holomorphicAdditiveSheaf :=
  additiveSheaf (SheafOfModules.unit (holomorphicStructureSheaf E M))

variable (E M) in
/-- Sheaf cohomology of holomorphic functions with its complex structure. -/
abbrev holomorphicCohomology (q : ℕ) :=
  moduleCohomology (SheafOfModules.unit (holomorphicStructureSheaf E M)) q

variable (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)

/-- The additive morphism on holomorphic functions, given by composition. -/
def holomorphicAdditiveMap :
    holomorphicAdditiveSheaf F N ⟶
      (BaseMap.push (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (holomorphicAdditiveSheaf E M) :=
  (sheafCompose _ (forget₂ RingCat AddCommGrpCat)).map (holomorphicStructureMap hf)

theorem holomorphicAdditiveMap_app (U : Opens N) (g : HolomorphicFunction F U)
    (x : Opens.comap ⟨f, hf.continuous⟩ U) :
    (show HolomorphicFunction E (Opens.comap ⟨f, hf.continuous⟩ U) from
      (holomorphicAdditiveMap hf).hom.app (op U) g) x = g ⟨f x, x.2⟩ := by
  rfl

theorem holomorphicAdditiveMap_scalar (c : ℂ) :
    additiveSheafMap (scalarEnd (.unit (holomorphicStructureSheaf F N)) c) ≫
        holomorphicAdditiveMap hf =
      holomorphicAdditiveMap hf ≫ (BaseMap.push (TopCat.ofHom ⟨f, hf.continuous⟩)).map
        (additiveSheafMap (scalarEnd (.unit (holomorphicStructureSheaf E M)) c)) := by
  ext W s
  rfl

include hf in
/-- Pullback along a holomorphic map in any cohomological degree. -/
def holomorphicCohomologyPullback (q : ℕ) :
    holomorphicCohomology F N q →ₗ[ℂ] holomorphicCohomology E M q where
  toFun := BaseMap.pullSheaf _ (holomorphicAdditiveMap hf) q
  map_add' := by
    intro x y
    exact (BaseMap.pullSheaf _ (holomorphicAdditiveMap hf) q).map_add x y
  map_smul' := by
    intro c x
    exact BaseMap.pullSheaf_square _ _ _ _ _ (holomorphicAdditiveMap_scalar hf c) x

end ComplexGeometry
