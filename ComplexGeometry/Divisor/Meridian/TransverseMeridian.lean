module

import ComplexGeometry.Divisor.Meridian.TransverseDisks
public import ComplexGeometry.AnalyticSet.Meridian.Kernel.MeridianClasses
public import ComplexGeometry.Divisor.Weight.WeightedOrder

/-!
# Meridians around a single smooth component

The center lies on exactly one zero locus. The simple order fixes the
orientation. The disk may be chosen arbitrarily small before rescaling.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Metric

variable {E M J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {ι : J → Type*}
  {L : ∀ i, LineCocycle E M (ι i)} {s : ∀ i, (L i).sections} {V : Opens M}

/-- Positive meridians represented by transverse disks meeting only the
specified component, in the open set away from all components. -/
def transverseMeridians (L : ∀ i, LineCocycle E M (ι i)) (s : ∀ i, (L i).sections)
    (V : Opens M) (i : J) : Set (FirstHomology V) :=
  {u | ∃ d : ℂ → M, ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ∞ d (ball 0 1) ∧
    (L i).orderAlong (s i) d = 1 ∧ (∀ k, k ≠ i → (s k).val (d 0) ≠ 0) ∧
    ∃ j : C(UpperDisc.disc, V), (∀ z, (j z).val = d z.val) ∧ UpperDisc.meridian j = u}

theorem transverseMeridians_subset_fillingMeridians
    (hV : ∀ x ∈ V, ∀ i, (s i).val x ≠ 0) (i : J) :
    transverseMeridians L s V i ⊆ fillingMeridians E V := by
  rintro u ⟨d, hd, hi, hk, j, hj, hju⟩
  have hd0 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ d 0 :=
    hd.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hzero : (s i).val (d 0) = 0 := by
    by_contra hn
    have hh := (orderAlong_eq_zero hd0).mpr hn
    rw [hi] at hh
    exact one_ne_zero hh
  refine ⟨d, hd, ?_, j, hj, hju⟩
  intro hmem
  exact (hV (d 0) hmem i) hzero

theorem HasTransverseArcs.nonempty_transverseMeridians
    [Finite J] [CompleteSpace E] [IsManifold 𝓘(ℂ, E) ∞ M]
    (h : HasTransverseArcs L s) (hV : ∀ x, x ∈ V ↔ ∀ i, (s i).val x ≠ 0) (i : J) :
    (transverseMeridians L s V i).Nonempty := by
  obtain ⟨d, hd, hi, hk, j, hj⟩ := h.exists_filling_disk hV i
  exact ⟨UpperDisc.meridian j, d, hd, hi, hk, j, hj, rfl⟩

end ComplexGeometry.LineCocycle
