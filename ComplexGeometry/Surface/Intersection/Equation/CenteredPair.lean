module

public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Surface.Blowup.Chart.AdaptedBlowup
import ComplexGeometry.Surface.Intersection.Equation.PairDifferential

/-!
# Two centered scalar parameters on a surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M}
variable [IsManifold 𝓘(ℂ,E) ∞ M]

open PointBlowup

theorem exists_centered_pair (e : E ≃L[ℂ] ℂ × ℂ) (x : M) :
    ∃ r u : M → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ r x ∧
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ u x ∧ r x = 0 ∧ u x = 0 ∧
      Bijective ((modelDifferential E ℂ r x).prod (modelDifferential E ℂ u x)) := by
  let d := centeredChart e x
  have hd : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ d x :=
    (centeredCoordinates e x).isLocalDiffeomorphAt _ _ _ (mem_centeredChart_source e x)
  let A := ContinuousLinearMap.fst ℂ ℂ ℂ
  let B := ContinuousLinearMap.snd ℂ ℂ ℂ
  refine ⟨A ∘ d,B ∘ d,A.contMDiff.contMDiffAt.comp x hd.contMDiffAt,
    B.contMDiff.contMDiffAt.comp x hd.contMDiffAt,?_,?_,?_⟩
  · exact (congrArg A (centeredChart_self e x)).trans (map_zero _)
  · exact (congrArg B (centeredChart_self e x)).trans (map_zero _)
  have he : (modelDifferential E ℂ (A ∘ d) x).prod (modelDifferential E ℂ (B ∘ d) x) =
      modelDifferential E (ℂ × ℂ) d x := by
    apply LinearMap.ext
    intro v
    exact Prod.ext (modelDifferential_linear_comp A hd.contMDiffAt v)
      (modelDifferential_linear_comp B hd.contMDiffAt v)
  rw [he]
  exact (hd.mfderivToContinuousLinearEquiv (by simp)).bijective

theorem exists_centered_detect (e : E ≃L[ℂ] ℂ × ℂ) (x : M) {v : E} (hn : v ≠ 0) :
    ∃ r : M → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ r x ∧ r x = 0 ∧
      modelDifferential E ℂ r x v ≠ 0 := by
  obtain ⟨r,u,hr,hu,hr0,hu0,hi⟩ := exists_centered_pair e x
  by_cases h₁ : modelDifferential E ℂ r x v = 0
  · refine ⟨u,hu,hu0,fun h₂ ↦ hn (hi.injective ?_)⟩
    rw [map_zero]
    exact Prod.ext h₁ h₂
  exact ⟨r,hr,hr0,h₁⟩

end ComplexGeometry
