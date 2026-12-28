module

public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ANNS.ChapterII.CechBaseFunctor
public import ANNS.ChapterII.CechBaseComparison

/-!
# Functoriality of pullback in holomorphic cohomology

A Čech representative is needed only on the target.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison

variable {E F G : Type*} {M N P : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  [TopologicalSpace P] [ChartedSpace G P] {f : M → N} {g : N → P} {n : ℕ}

theorem holomorphicCohomologyPullback_id [T2Space M] [ParacompactSpace M]
    (x : holomorphicCohomology E M n) :
    holomorphicCohomologyPullback (f := id) (F := E) (E := E) contMDiff_id n x = x := by
  have hid : holomorphicAdditiveMap (contMDiff_id : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (id : M → M)) =
      BaseMap.identity (holomorphicAdditiveSheaf E M) := by
    ext W s
    rfl
  obtain ⟨z, rfl⟩ := (global_bijective (holomorphicAdditiveSheaf E M) n).2 x
  change BaseMap.pullSheaf _ (holomorphicAdditiveMap contMDiff_id) n _ = _
  rw [hid]
  change BaseMap.pullSheaf (𝟙 (TopCat.of M)) (BaseMap.identity (holomorphicAdditiveSheaf E M)) n
    (globalMap (holomorphicAdditiveSheaf E M) n z) = _
  rw [BaseMap.pullSheaf_global, BaseMap.pullGlobal_id]

theorem holomorphicCohomologyPullback_comp [T2Space P] [ParacompactSpace P]
    (hg : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, G) ∞ g) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)
    (x : holomorphicCohomology G P n) :
    holomorphicCohomologyPullback (hg.comp hf) n x =
      holomorphicCohomologyPullback hf n (holomorphicCohomologyPullback hg n x) := by
  have hcomp : holomorphicAdditiveMap (hg.comp hf) =
      BaseMap.compose (TopCat.ofHom ⟨g, hg.continuous⟩) (holomorphicAdditiveMap hg)
        (TopCat.ofHom ⟨f, hf.continuous⟩) (holomorphicAdditiveMap hf) := by
    ext W s
    rfl
  obtain ⟨z, rfl⟩ := (global_bijective (holomorphicAdditiveSheaf G P) n).2 x
  change BaseMap.pullSheaf _ (holomorphicAdditiveMap (hg.comp hf)) n _ =
    BaseMap.pullSheaf _ (holomorphicAdditiveMap hf) n
      (BaseMap.pullSheaf _ (holomorphicAdditiveMap hg) n _)
  rw [hcomp, BaseMap.pullSheaf_global, BaseMap.pullSheaf_global,
    BaseMap.pullSheaf_global]
  change globalMap (holomorphicAdditiveSheaf E M) n
    (BaseMap.pullGlobal ((TopCat.ofHom ⟨f, hf.continuous⟩) ≫ (TopCat.ofHom ⟨g, hg.continuous⟩))
      (BaseMap.compose (TopCat.ofHom ⟨g, hg.continuous⟩) (holomorphicAdditiveMap hg)
        (TopCat.ofHom ⟨f, hf.continuous⟩) (holomorphicAdditiveMap hf)) n z) = _
  rw [BaseMap.pullGlobal_comp]

end ComplexGeometry
