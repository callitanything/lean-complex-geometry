module

import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatioUnique
import ComplexGeometry.Fibration.Curve.CurveSurjection
import ComplexGeometry.Fibration.VerticalDivisor.FiberFactorCover
import ComplexGeometry.Divisor.Factorization.FactorProducts
import ComplexGeometry.Divisor.Arc.FactorArcs
public import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatio
import ComplexGeometry.Fibration.Curve.PulledParameter

/-!
# Fiber ratios for a section supported over isolated values

Compactness of a fiber suffices for the local construction. The
components are grouped by pairs of multiplicities in the pulled-back
parameter and the section. Each group admits a transverse arc.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {L : LineCocycle E M ι} {s : L.sections}
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) {b : B}

theorem exists_hasFiberRatioAt_of_local_support (ho : IsOpenMap p) (hc : IsClosedMap p)
    (hk : IsCompact (p ⁻¹' {b}))
    (hs : ∀ x, p x = b → ∀ᶠ y in 𝓝 x, s.val y = 0 → p y = b) :
    ∃ q, HasFiberRatioAt hp s b q := by
  by_cases hb : b ∈ range p
  · obtain ⟨U, hbU, hU, I, hI, hNI, ⟨C⟩⟩ := exists_fiberFactorCover hp ho hc hk hb hs
    let _ : Fintype I := hI
    let _ : Nonempty I := hNI
    let _ : Nonempty C.weights := C.nonempty_weights
    obtain ⟨t, ht, htval⟩ := exists_singleParameter_on hbU hU
    let q : ℚ := Finset.univ.inf' Finset.univ_nonempty
      (fun w : C.weights ↦ (w.val.2 : ℚ) / w.val.1)
    refine ⟨q, Or.inr ⟨U, hbU, hU, t, htval, C.weights, inferInstance,
      inferInstance, (fun _ ↦ I), C.line, C.component,
      (fun w ↦ w.val.1), (fun w ↦ w.val.2), ?_, C.presents_section,
      C.hasTransverseArcs, C.positive, rfl⟩⟩
    apply C.presents_scalar
    intro x
    exact htval _
  · refine ⟨0, Or.inl ⟨rfl, ?_⟩⟩
    intro x hx
    exact (hb ⟨x, hx⟩).elim

theorem existsUnique_hasFiberRatioAt_of_isolated (ho : IsOpenMap p) (hpr : IsProperMap p)
    (hsur : Surjective p) {S : Set B} (hs : ∀ᶠ c in 𝓝 b, c ∈ S → c = b)
    (hn : ∀ x, p x ∉ S → s.val x ≠ 0) :
    ∃! q, HasFiberRatioAt hp s b q := by
  have hlocal : ∀ x, p x = b → ∀ᶠ y in 𝓝 x, s.val y = 0 → p y = b := by
    intro x hx
    exact eventually_fiber_of_support hp.continuous hx hs hn
  obtain ⟨q, hq⟩ := exists_hasFiberRatioAt_of_local_support hp ho hpr.isClosedMap
    (hpr.isCompact_preimage (isCompact_singleton : IsCompact ({b} : Set B))) hlocal
  exact ⟨q, hq, fun q' hq' ↦ hq'.unique hq ho hpr.isClosedMap hsur⟩

variable [PreconnectedSpace M] [T2Space B] [Nontrivial B]

theorem existsUnique_hasFiberRatioAt (hpr : IsProperMap p) (hsur : Surjective p)
    {S : Set B} (hs : S.Finite) (hn : ∀ x, p x ∉ S → s.val x ≠ 0) (b : B) :
    ∃! q, HasFiberRatioAt hp s b q := by
  exact existsUnique_hasFiberRatioAt_of_isolated hp (isOpenMap_of_surjective_to_curve hp hsur)
    hpr hsur (eventually_eq_of_mem_finite hs b) hn

end ComplexGeometry.LineCocycle
