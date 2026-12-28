module

public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import ComplexGeometry.Sheaf.Coherent.Basic

/-!
# From a tuple of local generators to a morphism of module sheaves
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka.Transfer Oka.Stein.Thickening
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens X} {x : X}
  {I : Type} [Fintype I] {s : I → onOpen N U}

/-- Send each basis element to the designated section on the open set. -/
def tupleMap (s : I → onOpen N U) :
    SheafOfModules.free (R := (holomorphicStructureSheaf E X).over U) I ⟶ N.over U :=
  (N.over U).freeHomEquiv.symm (fun i ↦ Oka.SiteSections.sectionOver N U (s i))

omit [Fintype I] in
theorem cols_tupleMap [DecidableEq I] :
    cols N U (tupleMap s) = s := by
  funext i
  have e := congrArg (fun a : (N.over U).sections => a.val (op (Oka.SiteSections.sliceTop U)))
    (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection
      (fun i ↦ Oka.SiteSections.sectionOver N U (s i)) i)
  refine e.trans ?_
  exact rst_id N (s i)

omit [Fintype I] in
theorem epi_tupleMap (h : Generates N s) : Epi (tupleMap s) := by
  let hspan : ∀ (B : Over U) (t : Oka.Transfer.Sec N B.left) (q : X), q ∈ B.left →
      ∃ (T : Over U) (k : T ⟶ B), q ∈ T.left ∧
        Oka.SiteSections.res N k.left t ∈ Submodule.span
          ((holomorphicStructureSheaf E X).obj.obj (op T.left))
          (Set.range (fun j ↦ Oka.SiteSections.res N T.hom (s j))) := by
    intro B t q hq
    obtain ⟨T, k, ht, hT⟩ := h B.hom.le t q hq
    exact ⟨Over.mk (homOfLE (k.trans B.hom.le)), Over.homMk (homOfLE k), ht, hT⟩
  let G := Oka.SiteSections.generatingSections_over_of_locally_span N U s hspan
  exact G.epi

theorem Independent.mono_tupleMap (h : Independent s) : Mono (tupleMap s) := by
  classical
  apply (SheafOfModules.forget ((holomorphicStructureSheaf E X).over U)).mono_of_mono_map
  apply PresheafOfModules.mono_of_injective
  intro W
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  let Q := unop W
  have hr := (Oka.Transfer.kernel_eq N U (tupleMap s) Q z).mp hz
  rw [cols_tupleMap] at hr
  have hf := h Q.hom.le hr
  apply Oka.SiteSections.free_section_ext ((holomorphicStructureSheaf E X).over U) Q
  intro i
  have hi := hf i
  change (Oka.SiteSections.freeProjection ((holomorphicStructureSheaf E X).over U) i).val.app
    (op Q) z = (Oka.SiteSections.freeProjection ((holomorphicStructureSheaf E X).over U) i).val.app
    (op Q) 0
  rw [map_zero]
  exact hi

theorem IsFreeTuple.isIso_tupleMap (h : IsFreeTuple s) : IsIso (tupleMap s) := by
  let : Epi (tupleMap s) := epi_tupleMap h.1
  let : Mono (tupleMap s) := h.2.mono_tupleMap
  exact isIso_of_mono_of_epi (tupleMap s)

end HolomorphicModule

end ComplexGeometry
