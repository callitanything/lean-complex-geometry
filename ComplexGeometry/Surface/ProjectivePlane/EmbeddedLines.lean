module

public import ComplexGeometry.Surface.ProjectivePlane.PencilLines
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.Surface.ProjectivePlane.ParametrizedChart

/-!
# Embedding of the compactified pencil lines
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.ProjectivePlane

open Module

open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (e : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)
  (i : Fin 2) (c : ℂ)

theorem immersion_pencilLine (b : RiemannSphere) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ (pencilLine e i c) b ∧
      Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) (pencilLine e i c) b) := by
  induction b using OnePoint.rec with
  | coe z =>
    apply immersion_of_affine_parameter e i.succ (g := fun w ↦ (w,c))
      (by fun_prop) (ContinuousLinearMap.fst ℂ ℂ ℂ) (fun _ ↦ rfl)
    filter_upwards [(chartAt ℂ (↑z : RiemannSphere)).open_source.mem_nhds
      (mem_chart_source _ _)] with y hy
    rw [RiemannSphere.chartAt_coe] at hy ⊢
    induction y using OnePoint.rec with
    | infty => exact (hy rfl).elim
    | coe w => rfl
  | infty =>
    have hd : ContDiff ℂ ∞ (direction i c) := by
      unfold direction
      split_ifs <;> fun_prop
    let l := if i = 0 then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ
    have hl : LeftInverse l (direction i c) := by
      intro z
      simp only [l,direction]
      split <;> rfl
    apply immersion_of_affine_parameter e 0 hd l hl
    filter_upwards [(chartAt ℂ RiemannSphere.infinity).open_source.mem_nhds
      (mem_chart_source _ _)] with y hy
    rw [RiemannSphere.chartAt_infinity] at hy ⊢
    induction y using OnePoint.rec with
    | infty =>
      simp [direction,comp_apply,pencilCenter]
      rfl
    | coe w =>
      have hw : w ≠ 0 := fun h ↦ (RiemannSphere.mem_atInfinity_source _).mp hy (by rw [h])
      simp only [comp_apply,RiemannSphere.atInfinity_coe]
      exact pencilLine_chart_zero e i c hw

variable [T2Space X]

theorem embedded_pencilLine : IsEmbeddedRationalCurve E (pencilLine e i c) := by
  have h : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ (pencilLine e i c) :=
    fun b ↦ (immersion_pencilLine e i c b).1
  exact ⟨h,(h.continuous.isClosedEmbedding (injective_pencilLine e i c)).isEmbedding,
    fun b ↦ (immersion_pencilLine e i c b).2⟩

end ComplexGeometry.ProjectivePlane
