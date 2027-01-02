module

import ComplexGeometry.LineBundle.Section.Triviality
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
import ComplexGeometry.LineBundle.Exponential.ExponentiateCech
import ComplexGeometry.LineBundle.Log.LogScalarRange
import ComplexGeometry.LineBundle.Log.LogTrivial
import ComplexGeometry.Manifold.Topology.CompactHomology

/-!
# Detecting first holomorphic cohomology on a section and on the fibers
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space M] [T2Space B] [PreconnectedSpace M]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ) (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  [CompactSpace M] (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hc : ∀ b, IsConnected (p ⁻¹' {b}))
  {i : B → M} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) ∞ i) (hs : p ∘ i = id)

include hc hs in
theorem eq_zero_of_holomorphicFirstPullback_section_fibers
    (x : holomorphicCohomology E M 1)
    (hx : ∀ b,
      let A := regularFiberAtlas e hp b (fun z _ ↦ hd z)
      letI := A.chartedSpace
      holomorphicCohomologyPullback A.contMDiff_val 1 x = 0)
    (hxi : holomorphicCohomologyPullback hi 1 x = 0) :
    x = 0 := by
  classical
  choose L u hu using fun z : ℂ ↦ LineCocycle.exists_logAtlas_holomorphicClass (z • x)
  have htriv (z : ℂ) : (L z).IsTrivial := by
    have ht : ∀ b, (L z).IsTrivialOnRegularFiber e hp b (fun w _ ↦ hd w) := by
      intro b
      let A := regularFiberAtlas e hp b (fun w _ ↦ hd w)
      let := A.chartedSpace
      let := A.isManifold
      apply (u z).isTrivial_pullback_of_zero A.contMDiff_val
      rw [hu z, map_smul, hx b, smul_zero]
    have hiL : ((L z).pullback hi).IsTrivial := by
      apply (u z).isTrivial_pullback_of_zero hi
      rw [hu z, map_smul, hxi, smul_zero]
    exact LineCocycle.isTrivial_of_section_and_fibers e hp hp.continuous.isProperMap hd hc hi hs ht hiL
  have hr : (Set.range fun z ↦ (L z).picardClass).Countable := by
    apply (Set.countable_singleton (1 : PicardGroup E M)).mono
    rintro _ ⟨z, rfl⟩
    simpa only [Set.mem_singleton_iff] using (LineCocycle.picardClass_eq_one_iff _).mpr (htriv z)
  apply LineCocycle.LogAtlas.eq_zero_of_countable_picardClasses (E := E) (M := M) ?_ u hu hr
  change bettiNumber M 1 ≠ ⊤
  rw [bettiNumber_eq_finrank_rationalCohomology_compact E M 1]
  simp

end ComplexGeometry
