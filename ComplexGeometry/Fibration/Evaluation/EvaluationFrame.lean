module

public import ComplexGeometry.LineBundle.Tensor.Evaluation
public import ComplexGeometry.LineBundle.Frame.FrameComparison
public import ComplexGeometry.LineBundle.Frame.FrameIso

/-!
# Evaluating a homomorphism on a frame

A generator of a Hom line gives a bijection on sections when the
source is trivial. The generator need not be a nowhere-zero section.
-/

public section

open Function Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}

theorem bijective_evaluation_at_frame (K : LineCocycle E M κ)
    {s : L.sections} (hs : ∀ x, s.val x ≠ 0) :
    Bijective (fun a : L.Hom K ↦ a.mapSections s) := by
  have h : (fun a : L.Hom K ↦ a.mapSections s) = (evaluationAtFrameIso K hs).sectionsEquiv := by
    funext a
    exact (evaluationAtFrameIso_map hs a).symm
  rw [h]
  exact (evaluationAtFrameIso K hs).sectionsEquiv.bijective

theorem Hom.bijective_mapSections_of_generator (a : L.Hom K) (hL : L.IsTrivial)
    (ha : Bijective (fun g : HolomorphicFunction E M ↦ g • a)) :
    Bijective a.mapSections := by
  obtain ⟨s, hs⟩ := hL
  apply a.bijective_mapSections_of_frame hs rfl
  have hh := (bijective_evaluation_at_frame K hs).comp ha
  convert hh using 1
  funext g
  apply Subtype.ext
  funext x
  simp [Hom.mapSections_apply, sections_smul_apply, mul_assoc, mul_comm, mul_left_comm]

end ComplexGeometry.LineCocycle
