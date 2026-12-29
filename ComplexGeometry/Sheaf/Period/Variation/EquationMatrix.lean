module

public import ComplexGeometry.Manifold.Germ.ScalarGerm
public import ComplexGeometry.Algebra.Period.LocalEquations

/-!
# Linear equations obtained by pulling back holomorphic coefficients
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {I J B : Type} [Fintype I] [Fintype J]
  [TopologicalSpace B] [ChartedSpace ℂ B] {U : Opens B}
  {u : ℂ → B} {t : ℂ}

theorem exists_period_equation_matrix (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ u) (ht : u t ∈ U)
    (f : I → J → HolomorphicFunction ℂ U) :
    ∃ A : ℂ → (I → ℂ) →L[ℂ] (J → ℂ), DifferentiableAt ℂ A t ∧
      ∀ s (hs : u s ∈ U) (v : I → ℂ), A s v = 0 ↔
        ∀ j, (∑ i, v i * f i j ⟨u s,hs⟩) = 0 := by
  let g (i : I) (s : ℂ) (j : J) := holomorphicGerms.extend (f i j) (u s)
  let P (i : I) : (J → ℂ) →L[ℂ] (I → ℂ) →L[ℂ] (J → ℂ) :=
    StrongDual.smulRightL ℂ (I → ℂ) (J → ℂ) (ContinuousLinearMap.proj i)
  refine ⟨fun s ↦ ∑ i, P i (g i s), ?_, ?_⟩
  · apply DifferentiableAt.fun_sum
    intro i _
    apply (P i).differentiableAt.comp t
    apply differentiableAt_pi.mpr
    intro j
    exact ((holomorphicGerms.contMDiffAt_extend (f i j) ht).comp t
      (hu t)).contDiffAt.differentiableAt (by simp)
  · intro s hs v
    rw [funext_iff]
    apply forall_congr'
    intro j
    change ContinuousLinearMap.apply ℂ (J → ℂ) v (∑ i, P i (g i s)) j = _ ↔ _
    rw [map_sum, Finset.sum_apply]
    have h (i : I) : P i (g i s) v j = v i * f i j ⟨u s,hs⟩ :=
      congrArg (v i * ·) (holomorphicGerms.extend_apply (f i j) hs)
    change (∑ i, P i (g i s) v j) = 0 ↔ _
    simp only [h]

end ComplexGeometry
