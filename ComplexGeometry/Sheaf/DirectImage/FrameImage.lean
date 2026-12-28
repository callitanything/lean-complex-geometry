module

public import ComplexGeometry.Sheaf.Module.Frame.RestrictedFrame
public import ComplexGeometry.Sheaf.DirectImage.Local.LocalDerivedMap
public import ComplexGeometry.Sheaf.Coherent.Grauert

/-!
# Higher direct images of a sheaf with a frame on a tube
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Oka.Transfer Oka.Stein.Open

namespace OpenImage

variable {E F : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y] {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {U : Opens Y}

local notation "O" => SheafOfModules.unit (holomorphicStructureSheaf E X)
local notation "T" => pre (TopCat.ofHom (ContinuousMap.mk p hp.continuous)) U

/-- A frame throughout the tube identifies the higher direct images there. -/
def frameImageIso {s : HolomorphicModule.onOpen A T} (hs : HolomorphicModule.IsFrame A s)
    (q : ℕ) : restrict U (higherDirectImage hp O q) ≅ restrict U (higherDirectImage hp A q) :=
  imageIso (holomorphicFunctionsMap hp).ringMap U q (frameIso hs)

theorem subsingleton_imageStalk_of_frame {s : HolomorphicModule.onOpen A T}
    (hs : HolomorphicModule.IsFrame A s) {y : Y} (hy : y ∈ U) (q : ℕ)
    (h : Subsingleton (moduleStalk (higherDirectImage hp O q) y)) :
    Subsingleton (moduleStalk (higherDirectImage hp A q) y) := by
  obtain ⟨_,he⟩ := bijective_onStalk hy (frameImageIso hp hs q)
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨a,rfl⟩ := he u
  obtain ⟨b,rfl⟩ := he v
  rw [h.elim a b]

end OpenImage

end ComplexGeometry
