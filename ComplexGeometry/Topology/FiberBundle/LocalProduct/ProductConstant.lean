module

public import ANNS.ChapterII.CechBaseSingular
public import ANNS.ChapterII.CechBaseFunctor
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology
import ComplexGeometry.Topology.FiberBundle.Exact.ProductDeformation
import ComplexGeometry.Topology.FiberBundle.LocalProduct.NormalizedProduct

/-!
# Constant sheaf cohomology on a contractible product chart
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

variable {X Y Z B F : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace B] [TopologicalSpace F]
  {p : C(X, B)} {U : Opens B} (P : Type) [AddCommGroup P]

theorem pullConstant_id [T2Space X] [ParacompactSpace X] {n : ℕ}
    (x : Hs (GX (TopCat.of X) P) n) :
    BaseMap.pullConstant (𝟙 (TopCat.of X)) P n x = x := by
  have hid : BaseMap.constant (𝟙 (TopCat.of X)) P = BaseMap.identity (GX (TopCat.of X) P) := by
    ext W s
    rfl
  obtain ⟨z, rfl⟩ := (global_bijective (GX (TopCat.of X) P) n).2 x
  change BaseMap.pullSheaf (𝟙 (TopCat.of X)) (BaseMap.constant (𝟙 (TopCat.of X)) P) n _ = _
  rw [hid, BaseMap.pullSheaf_global, BaseMap.pullGlobal_id]

theorem pullConstant_comp [T2Space X] [ParacompactSpace X]
    (f : C(Y, X)) (g : C(Z, Y)) {n : ℕ} (x : Hs (GX (TopCat.of X) P) n) :
    BaseMap.pullConstant (TopCat.ofHom (f.comp g)) P n x =
      BaseMap.pullConstant (TopCat.ofHom g) P n
        (BaseMap.pullConstant (TopCat.ofHom f) P n x) := by
  have hc : BaseMap.constant (TopCat.ofHom (f.comp g)) P =
      BaseMap.compose (TopCat.ofHom f) (BaseMap.constant (TopCat.ofHom f) P)
        (TopCat.ofHom g) (BaseMap.constant (TopCat.ofHom g) P) := by
    ext W s
    rfl
  obtain ⟨z, rfl⟩ := (global_bijective (GX (TopCat.of X) P) n).2 x
  change BaseMap.pullSheaf _ (BaseMap.constant (TopCat.ofHom (f.comp g)) P) n _ =
    BaseMap.pullSheaf _ (BaseMap.constant (TopCat.ofHom g) P) n
      (BaseMap.pullSheaf _ (BaseMap.constant (TopCat.ofHom f) P) n _)
  rw [hc, BaseMap.pullSheaf_global, BaseMap.pullSheaf_global, BaseMap.pullSheaf_global]
  change globalMap (GX (TopCat.of Z) P) n
    (BaseMap.pullGlobal ((TopCat.ofHom g) ≫ (TopCat.ofHom f))
      (BaseMap.compose (TopCat.ofHom f) (BaseMap.constant (TopCat.ofHom f) P)
        (TopCat.ofHom g) (BaseMap.constant (TopCat.ofHom g) P)) n z) = _
  rw [BaseMap.pullGlobal_comp]

theorem FiberProductChart.injective_pullConstant_inclusionInTube [ContractibleSpace ↥U]
    [T2Space X] [ParacompactSpace ↥(p ⁻¹' (U : Set B))]
    (hU : LocallyContractibleSpace ↥(p ⁻¹' (U : Set B)))
    (t : FiberProductChart p (U : Set B) F) (a : U) (n : ℕ) :
    Function.Injective (BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p a)) P n) := by
  let s := t.normalized a.property
  have hs : s.slice a = inclusionInTube p a := by
    ext x
    exact t.isNormalized_normalized a.property x
  have hh : (ContinuousMap.id _).Homotopic ((inclusionInTube p a).comp s.coord) := by
    rw [← hs]
    exact s.homotopic_slice_coord a
  intro x y hxy
  have H : TopCat.Homotopy (𝟙 (TopCat.of ↥(p ⁻¹' (U : Set B))))
      (TopCat.ofHom ((inclusionInTube p a).comp s.coord)) := hh.some
  have hx := BaseMap.pullConstant_homotopy (P := P) hU H x
  have hy := BaseMap.pullConstant_homotopy (P := P) hU H y
  rw [pullConstant_id] at hx hy
  rw [pullConstant_comp] at hx hy
  exact hx.trans ((congrArg (BaseMap.pullConstant (TopCat.ofHom s.coord) P n) hxy).trans hy.symm)

end ComplexGeometry
