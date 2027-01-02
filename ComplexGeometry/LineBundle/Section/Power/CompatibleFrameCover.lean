module
public import ComplexGeometry.LineBundle.Section.Power.AmbientFrameRoot
public import ComplexGeometry.LineBundle.Morphism.Iso

/-!
# Refining a power model to compatible local frames
-/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {ι : Type*}
  (L : LineCocycle E X ι) (K : LineCocycle E X X) {m : ℕ} (hm : 0 < m)
  (e : (L.power m).Iso K) (U : X → Opens X) (hU : ∀ i, i ∈ U i) (hdom : K.domain = U)

include hm hU in
/-- Refine a centered model cover so that each model frame has a root in the original line. -/
theorem exists_power_compatible_frame_cover :
    ∃ (V : X → Opens X) (_ : ∀ i, i ∈ V i) (hVU : ∀ i, V i ≤ U i)
      (t : ∀ i, L.sectionsOn (V i)),
      ∀ i (y : V i), (t i).val y ≠ 0 ∧
        e.hom.val y.val * (t i).val y ^ m =
          (K.localFrame (show U i ≤ K.domain i by rw [hdom])).val (Opens.inclusion (hVU i) y) := by
  have hlocal (i : X) :
      ∃ (V : Opens X) (_ : i ∈ V) (hV : V ≤ U i) (t : L.sectionsOn V),
        ∀ y : V, t.val y ≠ 0 ∧
          e.hom.val y.val * t.val y ^ m =
            (K.localFrame (show U i ≤ K.domain i by rw [hdom])).val (Opens.inclusion hV y) := by
    let hKi : U i ≤ K.domain i := by rw [hdom]
    let v := K.localFrame hKi
    have hv : v.val ⟨i,hU i⟩ ≠ 0 := K.localFrame_ne_zero hKi ⟨i,hU i⟩
    exact L.exists_ambient_frame_root_of_power_iso hm e (U i) v (hU i) hv
  choose V hmem hle t ht using hlocal
  exact ⟨V,hmem,hle,t,ht⟩

end ComplexGeometry.LineCocycle
