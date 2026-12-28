module

public import ComplexGeometry.Sheaf.Module.Frame.MatchFrames
public import ComplexGeometry.Sheaf.Stalk.StalkExact

/-!
# Comparing two morphisms with a common lift of frames
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality
namespace OpenImage

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {P M N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V W : Opens X} {x : X}

variable (f : P ⟶ M) (g : P ⟶ N)
  (h : ∀ y ∈ U, ∀ v w, moduleStalkMap y f v = moduleStalkMap y f w →
    moduleStalkMap y g v = moduleStalkMap y g w)

include h in
theorem action_congr_of_stalk (i : V ≤ U) (v w : Sec P V)
    (he : action f V v = action f V w) : action g V v = action g V w := by
  apply eq_of_moduleGerm_eq
  intro y hy
  have ht := h y (i hy) (moduleGerm P hy v) (moduleGerm P hy w) (by
    rw [moduleStalkMap_germ,moduleStalkMap_germ]
    exact congrArg (moduleGerm M hy) he)
  rwa [moduleStalkMap_germ,moduleStalkMap_germ] at ht

variable (u : Sec P U) (hf : HolomorphicModule.IsFrame M (U := U) (action f U u))
  (hg : HolomorphicModule.IsFrame N (U := U) (action g U u))

include hf in
theorem surjective_action_of_frame (i : V ≤ U) :
    Surjective (action f V) := by
  intro t
  obtain ⟨a,rfl⟩ := exists_smul_restriction hf i t
  exact ⟨a • rst P i u,by rw [map_smul,action_res]⟩

include hf in
theorem epi_restrict_of_frame : Epi ((resF U _).map f) := by
  constructor
  intro A g₁ g₂ he
  ext V v
  obtain ⟨a,ha⟩ := surjective_action_of_frame f u hf (up_le U (Y := V.unop)) v
  change action g₁ V.unop _ = action g₂ V.unop _
  rw [← ha]
  exact congrArg (fun k ↦ action k V.unop a) he

include h in
theorem restrict_comp_matchFrames :
    (resF U _).map f ≫ (matchFrames hf hg).hom = (resF U _).map g := by
  ext V v
  let i := up_le U (Y := V.unop)
  obtain ⟨a,ha⟩ := exists_smul_restriction hf i (action f _ v)
  change action (matchFrames hf hg).hom V.unop (action f _ v) = action g _ v
  erw [← ha,matchFrames_apply hf hg V.unop a]
  have he : action f _ (a • rst P i u) = action f _ v := by rw [map_smul,action_res,ha]
  have ht := action_congr_of_stalk f g h i _ _ he
  rw [map_smul,action_res] at ht
  exact ht

include h hf hg in
theorem existsUnique_restrictedIso_of_frames :
    ∃! φ : restrict U M ≅ restrict U N, (resF U _).map f ≫ φ.hom = (resF U _).map g := by
  have := epi_restrict_of_frame f u hf
  refine ⟨matchFrames hf hg,restrict_comp_matchFrames f g h u hf hg,fun φ hφ ↦ ?_⟩
  exact CategoryTheory.Iso.ext ((cancel_epi ((resF U _).map f)).mp
    (hφ.trans (restrict_comp_matchFrames f g h u hf hg).symm))

end OpenImage

end ComplexGeometry
