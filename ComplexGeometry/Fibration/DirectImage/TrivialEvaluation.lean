module

public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
import ComplexGeometry.Fibration.Evaluation.Ratio.TransportRatio
import ComplexGeometry.LineBundle.Picard.Pullback
public import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatio
import ComplexGeometry.LineBundle.Picard.Order

/-!
# The evaluation section of a trivial direct image line

A trivialization gives an ordinary section of the original line.
It preserves the ratios and the entire pointwise nonvanishing set.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory

variable {E ι κ : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {L : LineCocycle E M ι} {A : LineCocycle ℂ B κ}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf)
  {q : B → ℚ} (h : ∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (q b))

include h in
theorem exists_section_of_trivial_directImage (ht : A.IsTrivial) :
    ∃ s : L.sections, (∀ b, HasFiberRatioAt hp s b (q b)) ∧
      ∀ x, s.val x ≠ 0 ↔ (evaluationHom hp φ.hom).val x ≠ 0 := by
  have hA : (A.pullback hp).picardClass = 1 := by
    rw [← PicardGroup.pullback_picardClass hp, (picardClass_eq_one_iff _).mpr ht, map_one]
  have hclass : ((A.pullback hp).homLine L).picardClass = L.picardClass := by
    simp [homLine, picardClass_tensor, picardClass_power, hA]
  obtain ⟨θ⟩ := (picardClass_eq_iff _ _).mp hclass
  refine ⟨θ.sectionsEquiv (evaluationHom hp φ.hom), fun b ↦ (h b).map_iso θ, ?_⟩
  intro x
  rw [Iso.sectionsEquiv_apply]
  exact mul_ne_zero_iff_left (θ.ne_zero x)

end ComplexGeometry.LineCocycle
