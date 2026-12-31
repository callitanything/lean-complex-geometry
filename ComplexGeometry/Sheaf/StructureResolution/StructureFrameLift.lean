module

public import ComplexGeometry.Sheaf.StructureResolution.Basic
public import ComplexGeometry.LineBundle.Section.HolomorphicOpenLine
public import ComplexGeometry.LineBundle.Frame.LocalFrame

/-!
# One ambient quotient section representing a frame of the first direct image
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace StructureResolution

open HolomorphicOpen

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F Y]
  {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {ι : Type*} {R : LineCocycle F Y ι} (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)

/-- Fix one representative of a whole frame before choosing any local
presentation of the structure module. -/
theorem exists_frame_lift (y : Y) :
    ∃ V : Opens Y, y ∈ V ∧ ∃ r : R.sectionsOn V, (∀ z, r.val z ≠ 0) ∧
      ∃ t : Sec (quotient E X) (fiberTube hp.continuous V),
        action (boundary hp) V t = action ρ.hom V r := by
  let D := R.domain (R.indexAt y)
  let r := R.localFrame (le_refl D)
  obtain ⟨V,i,hv,t,ht⟩ := lift hp (R.mem_domain y) (action ρ.hom D r)
  exact ⟨V,hv,R.restrictSections i r,
    fun z ↦ R.localFrame_ne_zero (le_refl D) (Opens.inclusion i z),t,
    ht.trans (action_res ρ.hom i r).symm⟩

end StructureResolution

end ComplexGeometry
