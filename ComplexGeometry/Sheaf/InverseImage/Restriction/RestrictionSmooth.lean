module

public import ComplexGeometry.Sheaf.InverseImage.Germ.SubsetRestriction

/-!
# Holomorphic restriction on a smooth subspace
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E F : Type*} {M : Type} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {Z : Set M} [ChartedSpace F ↥Z]
  (h : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : Z → M))

include h in
theorem IsHolomorphicRestriction.contMDiff {U : Opens ↥Z} {g : U → ℂ}
    (hg : IsHolomorphicRestriction E g) :
    ContMDiff 𝓘(ℂ, F) 𝓘(ℂ) ∞ g := by
  intro x
  obtain ⟨f, hf, he⟩ := hg x
  have hc : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ (fun y : U ↦ f y.val.val) x :=
    hf.comp x (h.contMDiffAt.comp x contMDiff_subtypeVal.contMDiffAt)
  exact hc.congr_of_eventuallyEq he

def restrictionsToFunctions :
    (holomorphicRestrictions E Z).sheaf ⟶ holomorphicAdditiveSheaf F ↥Z where
  hom := {
    app := fun U ↦ AddCommGrpCat.ofHom {
      toFun := fun s ↦ (⟨s.val, IsHolomorphicRestriction.contMDiff h s.property⟩ :
        HolomorphicFunction F (U.unop : Opens ↥Z))
      map_zero' := by
        rfl
      map_add' := by
        intro s t
        rfl
    }
    naturality := by
      intro U V i
      rfl
  }

set_option backward.isDefEq.respectTransparency false in
theorem holomorphicCohomologyPullback_restriction (q : ℕ) (x : holomorphicCohomology E M q) :
    holomorphicCohomologyPullback h q x =
      Sheaf.H.map (restrictionsToFunctions h) q (holomorphicRestriction E Z q x) := by
  let i := TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥Z, M))
  let a := (locallyExtends_inclusion E Z).restrictionMap
  have hsquare : (𝟙 (holomorphicAdditiveSheaf E M)) ≫ holomorphicAdditiveMap h =
      a ≫ (BaseMap.push i).map (restrictionsToFunctions h) := by
    ext U s
    rfl
  have hh := BaseMap.pullSheaf_square i a (holomorphicAdditiveMap h)
    (𝟙 (holomorphicAdditiveSheaf E M)) (restrictionsToFunctions h) hsquare x
  rw [Sheaf.H.map_id_apply] at hh
  change BaseMap.pullSheaf i (holomorphicAdditiveMap h) q x =
    Sheaf.H.map (restrictionsToFunctions h) q (BaseMap.pullSheaf i a q x)
  exact hh

end ComplexGeometry
