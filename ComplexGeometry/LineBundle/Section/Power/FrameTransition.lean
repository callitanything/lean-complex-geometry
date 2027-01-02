module
public import ComplexGeometry.LineBundle.Morphism.Iso
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Sheaves.Presheaf
public import ComplexGeometry.LineBundle.Section.Power.CompatibleFrameCover
import ComplexGeometry.Manifold.Canonical.Section.PowerRestriction

/-!
# Transitions between power-compatible local frames
-/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {ι : Type*}
  (L : LineCocycle E X ι) {V : X → Opens X} (t : ∀ i, L.sectionsOn (V i))

/-- The coefficient transition from frame i to frame j on the overlap. -/
@[expose] def frameTransition (i j : X) (y : (V i ⊓ V j : Opens X)) : ℂ :=
  (L.restrictSections inf_le_left (t i)).val y / (L.restrictSections inf_le_right (t j)).val y

@[simp] theorem frameTransition_apply (i j : X) (y : (V i ⊓ V j : Opens X)) :
    frameTransition L t i j y =
      (t i).val (Opens.inclusion inf_le_left y) / (t j).val (Opens.inclusion inf_le_right y) := by
  simp [frameTransition]

/-- A ratio of nonvanishing local frames is holomorphic on the overlap. -/
theorem frameTransition_contMDiff
    (ht : ∀ i (y : V i), (t i).val y ≠ 0) (i j : X) :
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (frameTransition L t i j) := by
  exact (L.restrict (V i ⊓ V j)).contMDiff_div
    (L.restrictSections inf_le_right (t j))
    (fun y ↦ ht j (Opens.inclusion inf_le_right y))
    (L.restrictSections inf_le_left (t i))

variable (K : LineCocycle E X X) {m : ℕ} (e : (L.power m).Iso K)
  (U : X → Opens X) (hdom : K.domain = U) (hVU : ∀ i, V i ≤ U i)

/-- The m-th power of the frame transition is the model coefficient transition. -/
theorem frameTransition_pow
    (ht : ∀ i (y : V i), (t i).val y ≠ 0 ∧
        e.hom.val y.val * (t i).val y ^ m =
          (K.localFrame (show U i ≤ K.domain i by rw [hdom])).val (Opens.inclusion (hVU i) y))
    (i j : X) (y : (V i ⊓ V j : Opens X)) :
    frameTransition L t i j y ^ m = K.factor i j y.val := by
  let yi : V i := Opens.inclusion inf_le_left y
  let yj : V j := Opens.inclusion inf_le_right y
  have hi : y.val ∈ K.domain i := by rw [hdom]; exact hVU i yi.property
  have hj : y.val ∈ K.domain j := by rw [hdom]; exact hVU j yj.property
  have hframe : (K.localFrame (show U i ≤ K.domain i by rw [hdom])).val
      (Opens.inclusion (hVU i) yi) = K.factor i j y.val *
      (K.localFrame (show U j ≤ K.domain j by rw [hdom])).val
        (Opens.inclusion (hVU j) yj) := by
    change K.factor i (K.indexAt y.val) y.val =
      K.factor i j y.val * K.factor j (K.indexAt y.val) y.val
    simpa only [mul_comm] using K.comp i j (K.indexAt y.val) y.val hi hj (K.mem_domain y.val)
  have h₁ := (ht i yi).2
  have h₂ := (ht j yj).2
  have heq : e.hom.val y.val * (t i).val yi ^ m =
      K.factor i j y.val * (e.hom.val y.val * (t j).val yj ^ m) := by
    rw [h₁,h₂]
    exact hframe
  have hn : (t j).val yj ≠ 0 := (ht j yj).1
  change ((t i).val yi / (t j).val yj) ^ m = K.factor i j y.val
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero _ hn)).mpr
  apply mul_left_cancel₀ (e.ne_zero y.val)
  calc
    e.hom.val y.val * (t i).val yi ^ m =
        K.factor i j y.val * (e.hom.val y.val * (t j).val yj ^ m) := heq
    _ = e.hom.val y.val * (K.factor i j y.val * (t j).val yj ^ m) := by ring

end ComplexGeometry.LineCocycle
