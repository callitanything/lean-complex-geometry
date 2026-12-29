module

public import ComplexGeometry.Sheaf.Comparison.ANNS.LineBundles
public import ComplexGeometry.Sheaf.Module.Tuple.TupleProjection
public import ComplexGeometry.Sheaf.Module.Tuple.TupleExpansion

/-!
# Columns of a local frame after changing rings
-/

@[expose] public section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite
noncomputable section

namespace ComplexGeometry.ANNSComparison

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))

open ANNS.ChapterII.Ringed
open ComplexGeometry.HolomorphicModule Oka.Transfer
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BaseFrame
variable {r : ℕ} {U : Opens M} (s : Fin r → onOpen N U)

abbrev moved : Fin r → Sec (changeBase E M e N) U := fun i ↦ s i

def columns :
    SheafOfModules.free (R := (coordinateAtlas E M e).scalarSheaf.over U) (Fin r) ⟶
      (changeBase E M e N).over U :=
  _root_.SheafOfModules.freeHomEquiv _ |>.symm
    (fun i ↦ Oka.SiteSections.sectionOver (changeBase E M e N) U (moved E M e N s i))

theorem cols_columns :
    cols (changeBase E M e N) U (columns E M e N s) = moved E M e N s := by
  funext i
  have h := congrArg (fun a : ((changeBase E M e N).over U).sections ↦
    a.val (op (Oka.SiteSections.sliceTop U)))
    (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection
      (fun i ↦ Oka.SiteSections.sectionOver (changeBase E M e N) U (moved E M e N s i)) i)
  refine h.trans ?_
  exact rst_id (changeBase E M e N) _

theorem relation (hs : IsFreeTuple s) {V : Opens M} (h : V ≤ U)
    (f : Fin r → Coeff (coordinateAtlas E M e).scalarSheaf V)
    (hf : Equation (changeBase E M e N) (moved E M e N s) h f) :
    ∀ i, f i = 0 := by
  have hz : IsRelation s h (fun i ↦ functionsEquiv E M e V (f i)) := hf
  intro i
  apply (functionsEquiv E M e V).injective
  rw [map_zero]
  exact hs.2 h hz i

theorem mono (hs : IsFreeTuple s) : Mono (columns E M e N s) := by
  let R := (coordinateAtlas E M e).scalarSheaf
  let P := changeBase E M e N
  apply (SheafOfModules.forget (R.over U)).mono_of_mono_map
  apply PresheafOfModules.mono_of_injective
  intro W
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  let Q := unop W
  have hr := (Oka.Transfer.kernel_eq P U (columns E M e N s) Q z).mp hz
  rw [cols_columns] at hr
  have hf := relation E M e N s hs Q.hom.le _ hr
  apply Oka.SiteSections.free_section_ext (R.over U) Q
  intro i
  change (Oka.SiteSections.freeProjection (R.over U) i).val.app (op Q) z =
    (Oka.SiteSections.freeProjection (R.over U) i).val.app (op Q) 0
  rw [map_zero]
  exact hf i

end BaseFrame

end ComplexGeometry.ANNSComparison
