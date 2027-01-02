module

import ComplexGeometry.Sheaf.Module.Frame.FrameLift
import ComplexGeometry.LineBundle.Stalk.LineStalkSurjection
import ComplexGeometry.LineBundle.Sheaf.RecoverFrame
public import ComplexGeometry.LineBundle.Sheaf.Basic
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame
public import ComplexGeometry.Sheaf.Module.Local.ModuleStalk
import ComplexGeometry.Divisor.LineBundle.InvertibleDivisorModule
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.LineBundle.Stalk.LineStalkScalars
import ComplexGeometry.Sheaf.Stalk.StalkScalarAction

/-!
# A simultaneous local generator for two quotient lines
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

open holomorphicGerms
open scoped moduleStalk
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type*} {L : LineCocycle E X ι}
  (f : P ⟶ M) (g : P ⟶ L.moduleSheaf)

theorem ne_zero_of_frame_lift (hx : x ∈ U) (a : Sec P U)
    (ha : HolomorphicModule.IsFrame M (U := U) (action f U a))
    (hg : Surjective (moduleStalkMap x g))
    (h : ∀ v w, moduleStalkMap x f v = moduleStalkMap x f w →
      moduleStalkMap x g v = moduleStalkMap x g w) :
    (show L.sectionsOn U from action g U a).val ⟨x,hx⟩ ≠ 0 := by
  obtain ⟨v,hv⟩ := (LineCocycle.surjective_stalkMap_iff_exists_unit g x).mp hg
  obtain ⟨u,hu⟩ := exists_smul_frameGerm hx ha (moduleStalkMap x f v)
  have he := h (u • moduleGerm P hx a) v (by
    rw [moduleStalkMap_smul,moduleStalkMap_germ]
    exact hu)
  rw [← he,moduleStalkMap_smul,LineCocycle.stalkEquiv_smul,IsUnit.mul_iff] at hv
  have hw := hv.2
  rw [holomorphicGerms.isUnit_iff,moduleStalkMap_germ,
    LineCocycle.value_stalkEquiv_moduleGerm L hx (action g U a)] at hw
  exact hw

/-- A single section whose two images are frames, after shrinking about the
point. Only the congruence at that point is needed to choose the section. -/
theorem exists_simultaneous_frame (hx : x ∈ U) {s : HolomorphicModule.onOpen M U}
    (hs : HolomorphicModule.IsFrame M s) (hf : Surjective (moduleStalkMap x f))
    (hg : Surjective (moduleStalkMap x g))
    (h : ∀ v w, moduleStalkMap x f v = moduleStalkMap x f w →
      moduleStalkMap x g v = moduleStalkMap x g w) :
    ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ ∃ a : Sec P V,
      HolomorphicModule.IsFrame M (U := V) (action f V a) ∧
      HolomorphicModule.IsFrame L.moduleSheaf (U := V) (action g V a) := by
  obtain ⟨D,hd,i,a,ha⟩ := exists_frame_lift f hx hs hf
  let t : L.sectionsOn D := action g D a
  let V : Opens X := ⟨Subtype.val '' {z | t.val z ≠ 0},
    D.isOpen.isOpenMap_subtypeVal _ ((L.restrict D).isOpen_nonzero t)⟩
  have j : V ≤ D := image_subset_iff.mpr fun z _ ↦ z.property
  refine ⟨V,⟨⟨x,hd⟩,ne_zero_of_frame_lift f g hd a ha hg h,rfl⟩,j.trans i,rst P j a,?_,?_⟩
  · rw [action_res]
    exact ha.restrict j
  · rw [action_res]
    apply L.isFrame_of_ne_zero (s := L.restrictSections j t)
    rintro ⟨_,z,hz,rfl⟩
    exact hz

end OpenImage

end ComplexGeometry
