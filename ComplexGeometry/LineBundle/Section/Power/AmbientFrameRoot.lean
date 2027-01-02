module
public import ComplexGeometry.LineBundle.Section.Power.LocalFrameRoot
import ComplexGeometry.LineBundle.Section.HolomorphicOpenLine
public import ComplexGeometry.LineBundle.Morphism.Iso

/-!
# Power-frame roots on ambient open subsets
-/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
open Oka Oka.Stein.Open
namespace ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {ι κ : Type*}
  (L : LineCocycle E X ι) {K : LineCocycle E X κ} {m : ℕ} (hm : 0 < m)
  (e : (L.power m).Iso K) (V : Opens X) (v : K.sectionsOn V)
  {x : X} (hx : x ∈ V) (hv : v.val ⟨x,hx⟩ ≠ 0)

include hm hx hv in
/-- A nonvanishing frame of a power model has a root on an ambient neighborhood. -/
theorem exists_ambient_frame_root_of_power_iso :
    ∃ (W : Opens X) (_ : x ∈ W) (hWV : W ≤ V) (t : L.sectionsOn W),
      ∀ y : W, t.val y ≠ 0 ∧ e.hom.val y.val * t.val y ^ m = v.val (Opens.inclusion hWV y) := by
  obtain ⟨W,hW,t,ht⟩ := L.exists_local_frame_root_of_power_iso hm V e v hv
  let W' : Opens X := up V W
  have hxW' : x ∈ W' := (up_mem V ⟨x,hx⟩).mpr hW
  have hWV : W' ≤ V := fun _ hy ↦ up_le V hy
  let t' : L.sectionsOn W' := (HolomorphicOpen.lineSections L V W).symm t
  refine ⟨W',hxW',hWV,t',?_⟩
  intro y
  have hh := ht ((HolomorphicOpen.upEquiv E V W).symm y)
  exact hh

end ComplexGeometry.LineCocycle
