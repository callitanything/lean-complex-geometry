module

public import ComplexGeometry.LineBundle.Section.Operations

/-!
# A continuous dual section from two generators
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

open scoped ComplexConjugate

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  (s t : L.sections)

/-- The dual of the first section for the metric from a generating pair. -/
def continuousDual (x : M) : ℂ :=
  conj (s.val x) / (s.val x * conj (s.val x) + t.val x * conj (t.val x))

private theorem norm_pair_ne {u v : ℂ} (h : u ≠ 0 ∨ v ≠ 0) :
    u * conj u + v * conj v ≠ 0 := by
  rw [Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add,Complex.ofReal_ne_zero,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  rcases h with h | h <;> positivity

theorem continuousDual_ne_zero_iff (x : M) :
    continuousDual s t x ≠ 0 ↔ s.val x ≠ 0 := by
  constructor
  · intro h he
    exact h (by simp [continuousDual,he])
  · intro h
    exact div_ne_zero (by simpa using h) (norm_pair_ne (Or.inl h))

theorem coeff_continuousDual {i : ι} {x : M} (hi : x ∈ L.domain i) :
    (L.power (-1)).coeff (continuousDual s t) i x =
      conj (L.coeff s.val i x) /
        (L.coeff s.val i x * conj (L.coeff s.val i x) +
         L.coeff t.val i x * conj (L.coeff t.val i x)) := by
  let c := L.factor (L.indexAt x) i x
  have hc : c ≠ 0 := L.factor_ne_zero (L.mem_domain _) hi
  have hc' : conj c ≠ 0 := by simpa using hc
  change c ^ (-1 : ℤ) * (conj (s.val x) / _) =
    conj (c * s.val x) / (c * s.val x * conj (c * s.val x) + c * t.val x * conj (c * t.val x))
  rw [zpow_neg_one,map_mul,map_mul,show c * s.val x * (conj c * conj (s.val x)) +
    c * t.val x * (conj c * conj (t.val x)) =
    c * conj c * (s.val x * conj (s.val x) + t.val x * conj (t.val x)) by ring]
  rw [div_mul_eq_div_div,div_mul_eq_div_div,div_right_comm _ c (conj c),mul_div_cancel_left₀ _ hc']
  simp only [div_eq_mul_inv]
  ring

theorem continuousAt_coeff_continuousDual {i : ι} {x : M}
    (hi : x ∈ L.domain i) (h : s.val x ≠ 0 ∨ t.val x ≠ 0) :
    ContinuousAt ((L.power (-1)).coeff (continuousDual s t) i) x := by
  have hc (u : L.sections) : ContinuousAt (L.coeff u.val i) x :=
    (L.mem_sections_iff.mp u.property i).continuousOn.continuousAt
      ((L.domain i).isOpen.mem_nhds hi)
  have hs := Complex.continuous_conj.continuousAt.comp (hc s)
  have ht := Complex.continuous_conj.continuousAt.comp (hc t)
  have hn := norm_pair_ne (h.imp (L.coeff_eq_zero_iff s.val hi).not.mpr
    (L.coeff_eq_zero_iff t.val hi).not.mpr)
  apply (hs.div (((hc s).mul hs).add ((hc t).mul ht)) hn).congr_of_eventuallyEq
  filter_upwards [(L.domain i).isOpen.mem_nhds hi] with y hy
  exact coeff_continuousDual s t hy

end ComplexGeometry.LineCocycle
