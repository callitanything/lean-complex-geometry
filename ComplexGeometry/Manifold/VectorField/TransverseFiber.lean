module

import ComplexGeometry.Manifold.VectorField.CompactLift
import ComplexGeometry.Manifold.Submersion.SubmersionSection
import ComplexGeometry.Manifold.Derivative.LocalInverse
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Manifold.VectorField.ChartVelocity
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# A continuous field transverse to one regular fiber and supported away from critical points
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [FiniteDimensional ℂ E]
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) {b : B}

include hp in
theorem exists_transverse_field_of_regular_fiber {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (e : E ≃ₗ[ℂ] F × ℂ)
    (hr : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    ∃ W : X → E, (∀ x, ContinuousAt (chartVelocity W x) x) ∧
      (∀ x, p x = b → W x ≠ 0) ∧ (∀ x, modelDifferential E ℂ p x (W x) = 0 → W x = 0) ∧
      ∀ x, modelDifferential E ℂ p x = 0 → ∀ᶠ y in 𝓝 x, W y = 0 := by
  let U := {x | Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)} ∩ p ⁻¹' (chartAt ℂ b).source
  let S := p ⁻¹' {b}
  let f := (chartAt ℂ b) ∘ p
  have ho : IsOpen U := (isOpen_setOf_surjective_mfderiv e hp).inter
    ((chartAt ℂ b).open_source.preimage hp.continuous)
  have hs : IsCompact S := (isClosed_singleton.preimage hp.continuous).isCompact
  have hu : S ⊆ U := by
    intro x hx
    change p x = b at hx
    exact ⟨hr x hx,show p x ∈ (chartAt ℂ b).source by rw [hx]; exact mem_chart_source ℂ b⟩
  have hf (x : X) (hx : x ∈ S) : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x :=
    (isLocalDiffeomorphAt_chartAt (show p x ∈ (chartAt ℂ b).source from
      (hu hx).2)).contMDiffAt.comp x (hp x)
  have hd (x : X) (hx : x ∈ S) : modelDifferential E ℂ f x ≠ 0 := by
    apply LinearMap.surjective_iff_ne_zero.mp
    have h := isLocalDiffeomorphAt_chartAt (show p x ∈ (chartAt ℂ b).source from (hu hx).2)
    change Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) ((chartAt ℂ b) ∘ p) x)
    rw [mfderiv_comp x (h.contMDiffAt.mdifferentiableAt (by simp))
      ((hp x).mdifferentiableAt (by simp))]
    exact (h.mfderivToContinuousLinearEquiv (by simp)).surjective.comp (hr x hx)
  obtain ⟨W,ρ,_,hρ,_,hc,he,hz,ht⟩ := exists_positive_scalar_lift hs ho hu hf hd
  refine ⟨W,hc,?_,?_,?_⟩
  · intro x hx hw
    have h := he x
    rw [hw,map_zero,eq_comm,Complex.ofReal_eq_zero] at h
    exact (hρ x hx).ne' h
  · intro x hx
    by_cases hy : x ∈ U
    · apply hz
      rw [← Complex.ofReal_eq_zero,← he]
      have h := isLocalDiffeomorphAt_chartAt (show p x ∈ (chartAt ℂ b).source from hy.2)
      change mfderiv 𝓘(ℂ,E) 𝓘(ℂ) ((chartAt ℂ b) ∘ p) x (W x) = 0
      rw [mfderiv_comp x (h.contMDiffAt.mdifferentiableAt (by simp))
        ((hp x).mdifferentiableAt (by simp))]
      exact (congrArg (mfderiv 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ b) (p x))
        (show mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x (W x) = 0 from hx)).trans (map_zero _)
    exact (ht x hy).self_of_nhds
  · intro x hx
    exact ht x (fun h ↦ LinearMap.surjective_iff_ne_zero.mp
      (show Surjective (modelDifferential E ℂ p x) from h.1) hx)

end ComplexGeometry
