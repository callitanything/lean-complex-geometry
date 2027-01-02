module

import ComplexGeometry.Fibration.Evaluation.Ratio.Divisor
import ComplexGeometry.Fibration.VerticalDivisor.UniqueDirectImage
import ComplexGeometry.Fibration.Evaluation.Ratio.TransportRatio
public import ComplexGeometry.Fibration.DirectImage.TrivialRegularFiber
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatio
public import Mathlib.Topology.LocallyFinsupp
import ComplexGeometry.Fibration.DirectImage.Adjunction
import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatioUnique

/-!
# Independence of the presentation of the direct image

Changing either the base line or the sheaf isomorphism preserves
the ratio at every point, including the critical values.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory

section

variable {E ι κ μ : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {L : LineCocycle E M ι} {A : LineCocycle ℂ B κ} {C : LineCocycle ℂ B μ}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf)
  (ψ : C.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf)

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem hasFiberRatioAt_evaluation_iff {b : B} {q : ℚ} :
    HasFiberRatioAt hp (evaluationHom hp φ.hom) b q ↔
      HasFiberRatioAt hp (evaluationHom hp ψ.hom) b q := by
  have hφ : IsIso (directMap hp (evaluationHom hp φ.hom)) := by
    rw [directMap_evaluationHom]
    infer_instance
  have hψ : IsIso (directMap hp (evaluationHom hp ψ.hom)) := by
    rw [directMap_evaluationHom]
    infer_instance
  obtain ⟨d, hd⟩ := exists_directImage_remainder_iso hp hφ hψ
  constructor
  · intro h
    have hh := HasFiberRatioAt.map_iso h d
    rw [hd] at hh
    exact hh
  · intro h
    have hh := HasFiberRatioAt.map_iso h d.symm
    rw [← hd] at hh
    have hcancel : d.symm.sectionsEquiv (d.sectionsEquiv (evaluationHom hp φ.hom)) =
        evaluationHom hp φ.hom := by
      change d.sectionsEquiv.symm (d.sectionsEquiv (evaluationHom hp φ.hom)) = _
      exact d.sectionsEquiv.symm_apply_apply _
    rw [hcancel] at hh
    exact hh

theorem evaluationDivisor_eq (ho : IsOpenMap p) (hc : IsClosedMap p) (hs : Surjective p)
    {Q R : Function.locallyFinsupp B ℚ} (h : ∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (Q b))
    (g : ∀ b, HasFiberRatioAt hp (evaluationHom hp ψ.hom) b (R b)) :
    Q = R := by
  ext b
  exact (h b).unique ((hasFiberRatioAt_evaluation_iff hp φ ψ).mpr (g b)) ho hc hs

end

variable {E F ι : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {L : LineCocycle E M ι} (hpr : IsProperMap p)
  [T2Space M] [T2Space B] [PreconnectedSpace M] [Nontrivial B]
  (ht : ∀ᶠ b in Filter.codiscrete B, ∃ hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      IsConnected (p ⁻¹' {b}) ∧ L.IsTrivialOnRegularFiber e hp b hd)

include hpr ht in
theorem existsUnique_evaluationDivisor :
    ∃! Q : Function.locallyFinsupp B ℚ,
      ∃ (A : LineCocycle ℂ B B) (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf),
        ∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (Q b) := by
  obtain ⟨A, φ, Q, hQ, huniq⟩ := exists_directImageLine_with_ratios e hp hpr ht
  refine ⟨Q, ⟨A, φ, hQ⟩, ?_⟩
  rintro R ⟨C, ψ, hR⟩
  apply huniq R
  intro b
  exact (hasFiberRatioAt_evaluation_iff hp φ ψ).mpr (hR b)

end ComplexGeometry.LineCocycle
