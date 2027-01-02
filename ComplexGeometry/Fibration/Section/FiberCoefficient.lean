module

import ComplexGeometry.Fibration.Canonical.Restriction.RegularLineRestriction
import ComplexGeometry.LineBundle.Section.Ratio
import ComplexGeometry.Manifold.Submersion.SubmersionSection
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Descent of a proportionality coefficient

A holomorphic section may have zeros even when its fiber restriction
generates. For the quotient, choose one regular point with nonzero
denominator and use a local section of the projection there.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {M B E F D ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × D)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  {K : LineCocycle E M ι}

include e hp in
theorem contMDiffAt_of_fiber_coefficient {s v : K.sections} {f : B → ℂ}
    (h : ∀ y, v.val y = f (p y) * s.val y)
    {x : M} (hx : s.val x ≠ 0) (hd : Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) :
    ContMDiffAt 𝓘(ℂ, D) 𝓘(ℂ) ∞ f (p x) := by
  obtain ⟨V, σ, hxV, hσ, hsm, hright⟩ := exists_local_section_of_surjective_mfderiv e hp hd
  have hσ' := (hsm (p x) hxV).contMDiffAt (V.isOpen.mem_nhds hxV)
  have hn : s.val (σ (p x)) ≠ 0 := hσ.symm ▸ hx
  have hq := (K.contMDiffAt_div v s hn).comp (p x) hσ'
  apply hq.congr_of_eventuallyEq
  filter_upwards [V.isOpen.mem_nhds hxV,
    hσ'.continuousAt.preimage_mem_nhds ((K.isOpen_nonzero s).mem_nhds hn)] with y hy hne
  change f y = v.val (σ y) / s.val (σ y)
  rw [h, hright y hy, mul_div_cancel_right₀ _ hne]

variable {U : Opens B} (b : U)
  (hd : ∀ x, p x = b.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))
  (hr : let C := regularFiberAtlas e hp b.val hd
        letI := C.chartedSpace
        letI := C.isManifold
        Module.finrank ℂ (K.pullback C.contMDiff_val).sections = 1)

include hr in
theorem exists_coefficient_on_regular_fiber {s : K.sectionsOn (fiberTube hp.continuous U)}
    (hs : ∃ x, tubeProjection hp.continuous U x = b ∧ s.val x ≠ 0)
    (v : K.sectionsOn (fiberTube hp.continuous U)) :
    ∃ z : ℂ, ∀ x, tubeProjection hp.continuous U x = b → v.val x = z * s.val x := by
  have hne := (K.restrictToRegularFiber_ne_zero_iff e hp b hd s).mpr hs
  obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).mp hr
    (K.restrictToRegularFiber e hp b hd v)
  refine ⟨z, fun x hx ↦ ?_⟩
  have hmem : x ∈ range (fiberToTube hp b) := by rw [range_fiberToTube]; exact hx
  obtain ⟨y, rfl⟩ := hmem
  exact (congrFun (congrArg Subtype.val hz) y).symm

end ComplexGeometry.LineCocycle
