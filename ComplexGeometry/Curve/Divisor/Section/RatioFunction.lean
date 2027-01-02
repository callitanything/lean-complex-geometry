module

import ComplexGeometry.Fibration.Evaluation.Ratio.RatioSupport
import ComplexGeometry.Fibration.Evaluation.Ratio.RatioDivisor
public import Mathlib.Topology.DiscreteSubset
public import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatio
public import Mathlib.Topology.LocallyFinsupp
import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatioUnique

/-!
# Characterization of sections admitting a rational divisor of fiber ratios

This includes noncompact bases and allows infinitely many exceptional
fibers with no accumulation in the base.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {L : LineCocycle E M ι} {s : L.sections}
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (ho : IsOpenMap p) (hpr : IsProperMap p) (hs : Surjective p)

include ho hpr hs

theorem existsUnique_ratioDivisor_iff :
    (∃! Q : Function.locallyFinsupp B ℚ, ∀ b, HasFiberRatioAt hp s b (Q b)) ↔
      ∀ᶠ b in Filter.codiscrete B, ∀ x, p x = b → s.val x ≠ 0 := by
  classical
  let : T1Space B := ChartedSpace.t1Space ℂ B
  constructor
  · rintro ⟨Q, hQ, _⟩
    apply mem_codiscrete_iff_forall_mem_nhdsNE.mpr
    intro b
    apply (existsUnique_hasFiberRatioAt_iff hp ho hpr hs).mp
    refine ⟨Q b, hQ b, ?_⟩
    intro q hq
    exact hq.unique (hQ b) ho hpr.isClosedMap hs
  · intro h
    have hlocal : ∀ b, ∃! q, HasFiberRatioAt hp s b q := by
      intro b
      apply (existsUnique_hasFiberRatioAt_iff hp ho hpr hs).mpr
      exact mem_codiscrete_iff_forall_mem_nhdsNE.mp h b
    choose q hq using fun b ↦ (hlocal b).exists
    let Q := ratioDivisor ho hpr.isClosedMap hs hq
    refine ⟨Q, ?_, ?_⟩
    · intro b
      exact hq b
    · intro R hR
      ext b
      exact (hR b).unique (hq b) ho hpr.isClosedMap hs

theorem existsUnique_ratioDivisor_off_discrete {S : Set B} (hc : IsClosed S) (hS : IsDiscrete S)
    (h : ∀ x, p x ∉ S → s.val x ≠ 0) :
    ∃! Q : Function.locallyFinsupp B ℚ, ∀ b, HasFiberRatioAt hp s b (Q b) := by
  apply (existsUnique_ratioDivisor_iff hp ho hpr hs).mpr
  let : T1Space B := ChartedSpace.t1Space ℂ B
  have hmem : Sᶜ ∈ Filter.codiscrete B := compl_mem_codiscrete_iff.mpr ⟨hc, hS⟩
  filter_upwards [hmem] with b hb x hx
  apply h x
  change b ∉ S at hb
  simpa only [hx] using hb

end ComplexGeometry.LineCocycle
