module

public import ComplexGeometry.Sheaf.InverseImage.Along.RestrictionAlong
public import ComplexGeometry.Sheaf.Open.Structure.HolomorphicPullbackComp

/-!
# Comparison of restriction to a subset and restriction through an open set
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E : Type*} {M : Type} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  {Z : Set M} {D : Opens M} {G : Type} [AddCommGroup G]

variable (E Z) in
theorem locallyExtends_inclusion :
    LocallyExtendsToManifold E E (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥Z, M)) := by
  intro z
  exact ⟨id, contMDiffAt_id, Filter.Eventually.of_forall (fun _ ↦ rfl)⟩

variable (E) in
theorem locallyExtends_open (h : Z ⊆ (D : Set M)) :
    LocallyExtendsToManifold (N := ↥D) E E (ContinuousMap.inclusion h) := by
  intro z
  obtain ⟨f, hf, he⟩ := exists_contMDiffAt_to_open (contMDiffAt_id (I := 𝓘(ℂ, E))) (h z.property)
  refine ⟨f, hf, ?_⟩
  filter_upwards [continuous_subtypeVal.continuousAt.tendsto.eventually he] with y hy
  apply Subtype.ext
  exact hy

variable (E Z) in
/-- Restriction to the sheaf of functions on a subset which locally
extend holomorphically to the ambient manifold. -/
def holomorphicRestriction (q : ℕ) :
    holomorphicCohomology E M q →+ Hs (holomorphicRestrictions E Z).sheaf q :=
  (locallyExtends_inclusion E Z).pullback q

theorem holomorphicRestriction_constant (k : G →+ ℂ) (q : ℕ)
    (x : Hs (GX (TopCat.of M) G) q) :
    holomorphicRestriction E Z q (Sheaf.H.map (constantToHolomorphic E M k) q x) =
      Sheaf.H.map (constantToRestrictions E Z k) q (BaseMap.pullConstant (Trace.incl Z) G q x) := by
  exact (locallyExtends_inclusion E Z).pullback_constant k q x

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem holomorphicRestriction_open [T2Space M] [ParacompactSpace M]
    (h : Z ⊆ (D : Set M)) (q : ℕ) (x : holomorphicCohomology E M q) :
    holomorphicRestriction E Z q x =
      (locallyExtends_open E h).pullback q
        (holomorphicCohomologyPullback (contMDiff_subtypeVal (U := D)) q x) := by
  let g : C(↥Z, ↥D) := ContinuousMap.inclusion h
  let j : C(↥D, M) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hcomp : (locallyExtends_inclusion E Z).restrictionMap =
      BaseMap.compose (TopCat.ofHom j) (holomorphicAdditiveMap (contMDiff_subtypeVal (U := D)))
        (TopCat.ofHom g) (locallyExtends_open E h).restrictionMap := by
    ext W s
    rfl
  obtain ⟨z, rfl⟩ := (global_bijective (holomorphicAdditiveSheaf E M) q).2 x
  change BaseMap.pullSheaf _ (locallyExtends_inclusion E Z).restrictionMap q _ =
    BaseMap.pullSheaf _ (locallyExtends_open E h).restrictionMap q
      (BaseMap.pullSheaf _ (holomorphicAdditiveMap (contMDiff_subtypeVal (U := D))) q _)
  rw [hcomp, BaseMap.pullSheaf_global, BaseMap.pullSheaf_global, BaseMap.pullSheaf_global]
  change globalMap (holomorphicRestrictions E Z).sheaf q
    (BaseMap.pullGlobal ((TopCat.ofHom g) ≫ (TopCat.ofHom j))
      (BaseMap.compose (TopCat.ofHom j) (holomorphicAdditiveMap (contMDiff_subtypeVal (U := D)))
        (TopCat.ofHom g) (locallyExtends_open E h).restrictionMap) q z) = _
  rw [BaseMap.pullGlobal_comp]

end ComplexGeometry
