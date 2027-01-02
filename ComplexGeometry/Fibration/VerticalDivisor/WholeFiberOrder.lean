module

public import ComplexGeometry.Fibration.VerticalDivisor.VerticalOrder
public import Mathlib.Topology.LocallyFinsupp
import ComplexGeometry.Divisor.Residual.ResidualRestriction

/-!
# Forming the divisor of whole-fiber orders

Finite support on a compact base and locally finite support in general
are consequences of the local factorizations and surjectivity.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  {t : HolomorphicFunction ℂ B} {b : B}
  {r : B → ℕ}

theorem HasVerticalOrderAt.vanish {n : ℕ} (h : HasVerticalOrderAt hp u b n)
    (hn : n ≠ 0) {x : M} (hx : p x = b) : u.val x = 0 := by
  obtain ⟨U, hbU, hchart, t, ht, htval, w, hw, hres⟩ := h
  have hxU : p x ∈ U := hx ▸ hbU
  have hz : t ⟨p x, hxU⟩ = 0 := (ht.eq_zero_iff _).mpr (Subtype.ext hx)
  have he := congrFun (congrArg Subtype.val hw) ⟨x, hxU⟩
  simp only [toOpen_apply, sections_smul_apply] at he
  change u.val x = t ⟨p x, hxU⟩ ^ n * w.val ⟨x, hxU⟩ at he
  rw [hz, zero_pow hn, zero_mul] at he
  exact he

theorem HasVerticalOrderAt.eventually_ne_zero {n : ℕ} (h : HasVerticalOrderAt hp u b n) :
    ∀ᶠ c in 𝓝[≠] b, ∀ x, p x = c → u.val x ≠ 0 := by
  obtain ⟨U, hbU, hchart, t, ht, htval, w, hw, hres⟩ := h
  have hU : ∀ᶠ c in 𝓝 b, c ∈ U := U.isOpen.mem_nhds hbU
  filter_upwards [hU.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with c hc hcb x hx
  have hxU : p x ∈ U := hx ▸ hc
  have ht0 : t ⟨p x, hxU⟩ ≠ 0 := by
    intro hz
    have hh := (ht.eq_zero_iff _).mp hz
    have he := congrArg Subtype.val hh
    exact hcb (hx.symm.trans he)
  have hw0 := hres.ne_zero (x := ⟨x, hxU⟩) ht0
  have he := congrFun (congrArg Subtype.val hw) ⟨x, hxU⟩
  simp only [toOpen_apply, sections_smul_apply] at he
  change u.val x = t ⟨p x, hxU⟩ ^ n * w.val ⟨x, hxU⟩ at he
  rw [he]
  exact mul_ne_zero (pow_ne_zero n ht0) hw0

/-- The coefficients give a divisor, without assuming finiteness separately. -/
def verticalDivisor (hs : Surjective p) (h : ∀ b, HasVerticalOrderAt hp u b (r b)) :
    Function.locallyFinsupp B ℤ where
  toFun b := r b
  supportWithinDomain' := subset_univ _
  supportLocallyFiniteWithinDomain' := by
    intro b _
    have hh := eventually_nhdsWithin_iff.mp ((h b).eventually_ne_zero)
    refine ⟨{c | c ≠ b → ∀ x, p x = c → u.val x ≠ 0}, hh, ?_⟩
    apply (finite_singleton b).subset
    rintro c ⟨hc, hsupport⟩
    by_contra hcb
    obtain ⟨x, hx⟩ := hs c
    have hz : r c = 0 := by
      by_contra hn
      exact (hc hcb x hx) ((h c).vanish hn hx)
    apply hsupport
    simp [hz]

theorem verticalDivisor_apply (hs : Surjective p)
    (h : ∀ b, HasVerticalOrderAt hp u b (r b)) (b : B) :
    verticalDivisor hs h b = r b := by
  rfl

theorem verticalDivisor_nonneg (hs : Surjective p)
    (h : ∀ b, HasVerticalOrderAt hp u b (r b)) :
    0 ≤ verticalDivisor hs h := by
  intro b
  change (0 : ℤ) ≤ (r b : ℤ)
  exact Int.natCast_nonneg _

end ComplexGeometry.LineCocycle
