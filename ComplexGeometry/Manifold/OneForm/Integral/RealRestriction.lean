module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Restricting scalars on boundaryless complex manifolds

Keep the same charts and pointwise tangent vectors. Supply the real
manifold instance explicitly where it is used, without a global instance.
-/

public section

open Function Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E D M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace D B]
  {p : M → B} {x : M}

theorem isManifold_real (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    IsManifold 𝓘(ℝ, E) ∞ M := by
  apply isManifold_of_contDiffOn 𝓘(ℝ, E) ∞ M
  intro e e' he he'
  have h := (StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℂ, E)) he he').1
  exact h.restrict_scalars ℝ

theorem contMDiffAt_real (hp : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ p x := by
  rw [contMDiffAt_iff] at hp ⊢
  exact ⟨hp.1, hp.2.restrict_scalars ℝ⟩

theorem contMDiff_real (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ p := by
  intro x
  exact contMDiffAt_real (hp x)

theorem contMDiffOn_real {s : Set M} (hs : IsOpen s) (hp : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p s) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, D) ∞ p s := fun _ hx ↦
  (contMDiffAt_real (hp.contMDiffAt (hs.mem_nhds hx))).contMDiffWithinAt

theorem mfderiv_real_apply (hp : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p x) (v : E) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, D) p x v : D) = (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x v : D) := by
  have hr := (contMDiffAt_real hp).mdifferentiableAt (by simp)
  have hc := hp.mdifferentiableAt (by simp)
  rw [hr.mfderiv_abuse, hc.mfderiv_abuse]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  change fderiv ℝ (fun y ↦ chartAt D (p x) (p ((chartAt E x).symm y)))
    (chartAt E x x) v =
    fderiv ℂ (fun y ↦ chartAt D (p x) (p ((chartAt E x).symm y)))
      (chartAt E x x) v
  have hf := (contMDiffAt_iff.mp hp).2
  simp only [modelWithCornersSelf_coe, range_id] at hf
  change ContDiffWithinAt ℂ ∞ (fun y ↦ chartAt D (p x) (p ((chartAt E x).symm y)))
    univ (chartAt E x x) at hf
  have hdiff := (contDiffWithinAt_univ.mp hf).differentiableAt (by simp)
  exact congrArg (fun f : E →L[ℝ] D ↦ f v) ((hdiff.hasFDerivAt.restrictScalars ℝ).fderiv)

theorem surjective_mfderiv_real (hp : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p x)
    (hs : Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) :
    Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, D) p x) := by
  intro y
  obtain ⟨v, hv⟩ := hs y
  exact ⟨v, (mfderiv_real_apply hp v).trans hv⟩

end ComplexGeometry
