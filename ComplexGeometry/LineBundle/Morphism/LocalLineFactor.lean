module

import ComplexGeometry.Sheaf.Module.Frame.CommonFrameIso
import ComplexGeometry.LineBundle.Frame.SimultaneousFrames
public import ComplexGeometry.LineBundle.Sheaf.Basic
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame
public import ComplexGeometry.Sheaf.Module.Local.ModuleStalk
public import Oka.OpenResolution

/-!
# A unique local factorization between line quotients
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

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type*} {L : LineCocycle E X ι}
  (f : P ⟶ M) (g : P ⟶ L.moduleSheaf)

/-- The unique local comparison of two line quotients through a common map.
The surjectivity assumptions are needed only at the marked point. -/
theorem existsUnique_local_factor (hx : x ∈ U) {s : HolomorphicModule.onOpen M U}
    (hs : HolomorphicModule.IsFrame M s) (hf : Surjective (moduleStalkMap x f))
    (hg : Surjective (moduleStalkMap x g))
    (h : ∀ y ∈ U, ∀ v w, moduleStalkMap y f v = moduleStalkMap y f w →
      moduleStalkMap y g v = moduleStalkMap y g w) :
    ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ Epi ((resF V _).map f) ∧
      ∃! φ : restrict V M ≅ restrict V L.moduleSheaf,
        (resF V _).map f ≫ φ.hom = (resF V _).map g := by
  obtain ⟨V,hb,i,a,ha,ht⟩ := exists_simultaneous_frame f g hx hs hf hg (h x hx)
  exact ⟨V,hb,i,epi_restrict_of_frame f a ha,
    existsUnique_restrictedIso_of_frames f g (fun y hy ↦ h y (i hy)) a ha ht⟩

end OpenImage

end ComplexGeometry
