module

import ComplexGeometry.Divisor.Multiplicity.OrderPullback
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.Manifold.Function.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A holomorphic parameter with exactly one simple zero

Use an open curve as the domain. Every point has such a parameter
on every sufficiently small open neighborhood.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {t : HolomorphicFunction ℂ B} {b : B}

/-- The parameter is globally defined on the current open curve. -/
structure IsSingleParameter (t : HolomorphicFunction ℂ B) (b : B) : Prop where
  unique : ∀ z, t z = 0 → z = b
  simple : curveOrderAt t b = 1

theorem IsSingleParameter.eq_zero_iff (h : IsSingleParameter t b) (z : B) :
    t z = 0 ↔ z = b := by
  constructor
  · exact h.unique z
  · intro hz
    subst z
    by_contra hn
    have hh := (curveOrderAt_eq_zero t.contMDiff.contMDiffAt).mpr hn
    rw [h.simple] at hh
    exact one_ne_zero hh

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem IsSingleParameter.dense (h : IsSingleParameter t b) :
    Dense {z | t z ≠ 0} := by
  intro z
  by_contra hz
  have hn : (closure {z | t z ≠ 0})ᶜ ∈ 𝓝 z := isClosed_closure.isOpen_compl.mem_nhds hz
  have he : ∀ᶠ y in 𝓝 z, t y = 0 := by
    filter_upwards [hn] with y hy
    by_contra hne
    exact hy (subset_closure hne)
  have hzb := h.unique z he.self_of_nhds
  have ht := curveOrderAt_eq_top.mpr he
  rw [hzb, h.simple] at ht
  exact (by simp at ht)

theorem IsSingleParameter.restrict (h : IsSingleParameter t b) {U : Opens B} (hb : b ∈ U) :
    IsSingleParameter (holomorphicPullback (contMDiff_subtypeVal (U := U)) t) ⟨b, hb⟩ := by
  constructor
  · intro z hz
    apply Subtype.ext
    exact h.unique z.val hz
  · change curveOrderAt ((t : B → ℂ) ∘ (Subtype.val : U → B)) ⟨b, hb⟩ = 1
    rw [curveOrderAt_subtype _ t.contMDiff.contMDiffAt, h.simple]

theorem exists_singleParameter_on {U : Opens B} (hb : b ∈ U)
    (hU : (U : Set B) ⊆ (chartAt ℂ b).source) :
    ∃ t : HolomorphicFunction ℂ U, IsSingleParameter t ⟨b, hb⟩ ∧
      ∀ z : U, t z = curveParameter b z.val := by
  let t : HolomorphicFunction ℂ U := ⟨curveParameter b ∘ Subtype.val, by
    intro z
    have hz := ((contMDiffOn_curveParameter b) z.val (hU z.property)).contMDiffAt
      ((chartAt ℂ b).open_source.mem_nhds (hU z.property))
    exact contMDiffAt_subtype_iff.mpr hz⟩
  refine ⟨t, ⟨?_, ?_⟩, fun _ ↦ rfl⟩
  · intro z hz
    apply Subtype.ext
    exact (curveParameter_eq_zero_iff (hU z.property)).mp hz
  · change curveOrderAt (curveParameter b ∘ (Subtype.val : U → B)) ⟨b, hb⟩ = 1
    rw [curveOrderAt_subtype _ (contMDiffAt_curveParameter b), curveOrderAt_curveParameter]

end ComplexGeometry
