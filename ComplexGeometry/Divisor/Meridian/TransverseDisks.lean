module

import ComplexGeometry.AnalyticSet.Arc.ArcDilation
public import ComplexGeometry.Divisor.Weight.WeightedOrder
import ComplexGeometry.Curve.Germ.CurveDivisibility
public import ComplexGeometry.Analysis.HalfPlane.UpperDisc

/-!
# Transverse disks in a common open complement

An arc testing one component individually supplies a holomorphic filling
disk in the complement of the union, preserving its intersection order.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Metric

variable {E M J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {ι : J → Type*}
  {L : ∀ i, LineCocycle E M (ι i)} {s : ∀ i, (L i).sections} {V : Opens M}

theorem eventually_ne_zero_of_orderAlong_ne_top {κ : Type*} {A : LineCocycle E M κ}
    {t : A.sections} {d : ℂ → M} (hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ d 0)
    (h : A.orderAlong t d ≠ ⊤) : ∀ᶠ z in 𝓝[≠] 0, t.val (d z) ≠ 0 := by
  have hc := ((A.mem_sections_iff_at_index.mp t.property) (d 0)).comp 0 hd
  have hz := eventually_ne_zero_of_curveOrderAt_ne_top hc h
  have hdom : ∀ᶠ z in 𝓝 (0 : ℂ), d z ∈ A.domain (A.indexAt (d 0)) :=
    hd.continuousAt.eventually ((A.domain (A.indexAt (d 0))).isOpen.mem_nhds (A.mem_domain (d 0)))
  filter_upwards [hz, hdom.filter_mono nhdsWithin_le_nhds] with z hz hzd
  exact (A.coeff_eq_zero_iff t.val hzd).not.mp hz

variable [Finite J] [CompleteSpace E] [IsManifold 𝓘(ℂ, E) ∞ M]

theorem HasTransverseArcs.exists_filling_disk (h : HasTransverseArcs L s)
    (hV : ∀ x, x ∈ V ↔ ∀ i, (s i).val x ≠ 0) (i : J) :
    ∃ d : ℂ → M, ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ∞ d (ball 0 1) ∧
      (L i).orderAlong (s i) d = 1 ∧ (∀ k, k ≠ i → (s k).val (d 0) ≠ 0) ∧
      ∃ j : C(UpperDisc.disc, V), ∀ z, (j z).val = d z.val := by
  classical
  obtain ⟨c, hc, hi, hk⟩ := h i
  have htop (k : J) : (L k).orderAlong (s k) c ≠ ⊤ := by
    by_cases hki : k = i
    · subst k
      rw [hi]
      exact ENat.natCast_ne_top 1
    · rw [(orderAlong_eq_zero hc).mpr (hk k hki)]
      exact ENat.natCast_ne_top 0
  have hv : ∀ᶠ z in 𝓝[≠] (0 : ℂ), c z ∈ V := by
    filter_upwards [eventually_all.mpr (fun k ↦ eventually_ne_zero_of_orderAlong_ne_top hc (htop k))] with z hz
    exact (hV (c z)).mpr hz
  obtain ⟨r, hr, hd, j, hj⟩ := exists_filling_disk_of_arc hc hv
  refine ⟨fun z ↦ c (r * z), hd, ?_, ?_, j, hj⟩
  · rw [orderAlong_dilation (s i) hc hr, hi]
  · simpa using hk

end ComplexGeometry.LineCocycle
