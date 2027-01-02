module

public import ComplexGeometry.Surface.Metric.SelfDual.SolutionTransfer
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# A metric for the solvability criterion
-/

@[expose] public noncomputable section

open TauCeti Module Bundle Function Manifold
open scoped Manifold RealInnerProductSpace ContDiff
namespace ComplexGeometry.SurfaceAnalysis.Hodge

variable {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,F)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option Elab.async false

def Solvable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] : Prop :=
  ∀ (g : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x))
    (o : Manifold.Orientation 𝓘(ℝ,E) M (Fin 4)),
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x) := ⟨g.toRiemannianMetric⟩
    HasSolution o

theorem solvable_transfer (φ : Diffeomorph I J M N ∞) (he : finrank ℝ E = 4)
    (hs : Solvable E M) : Solvable F N := by
  intro g o'
  let hι : Fintype.card (Fin 4) = finrank ℝ E := by simp [he]
  have hd : ∀ x, (mfderiv I J φ x).IsInvertible := fun _ ↦ φ.isInvertible_mfderiv (by simp)
  have hf : ContMDiff I J 1 φ := φ.contMDiff.of_le (by simp)
  let o := o'.pullback hf hd hι
  have hf' : ContMDiff I J (∞ + 1) φ := φ.contMDiff.of_le (by simp)
  have hin : ∀ x, Injective (mfderiv I J φ x) := fun x ↦ (hd x).injective
  let r := g.pullback φ hf' hin
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨r.toRiemannianMetric⟩
  let : RiemannianBundle (fun x : N ↦ TangentSpace J x) := ⟨g.toRiemannianMetric⟩
  exact solution_transfer o o' φ
    (fun x v w ↦ (g.pullback_inner φ hf' hin x v w).symm)
    (o'.isOrientationPreservingAt_pullback hf hd hι) (hs r o)

end ComplexGeometry.SurfaceAnalysis.Hodge
