module

public import ComplexGeometry.Fibration.Evaluation.Floor.FloorDivisor
public import ComplexGeometry.Fibration.Evaluation.Ratio.FibreRatioUnique

/-!
# A locally finite rational divisor from fibre ratios

The ratios themselves have locally finite support. Local finiteness
of each individual rounded divisor would not suffice to show this.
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
  {q : B → ℚ} (ho : IsOpenMap p) (hc : IsClosedMap p) (hs : Surjective p)
  (h : ∀ b, HasFibreRatioAt hp u b (q b)) (k : ℕ)

include ho hc hs h in
theorem eventually_fibreRatio_eq_zero (b : B) :
    ∀ᶠ c in 𝓝[≠] b, q c = 0 := by
  filter_upwards [((h b).order ho hc hs 1).eventually_ne_zero] with c hc'
  have hc'' : ∀ x, p x = c → u.val x ≠ 0 := by
    intro x hx
    have hh := hc' x hx
    simpa using hh
  exact (h c).unique (Or.inl ⟨rfl, hc''⟩) ho hc hs

/-- The rational divisor before taking any integer parts. -/
def ratioDivisor : Function.locallyFinsupp B ℚ where
  toFun := q
  supportWithinDomain' := subset_univ _
  supportLocallyFiniteWithinDomain' := by
    have hn := eventually_fibreRatio_eq_zero ho hc hs h
    intro b _
    have hh := eventually_nhdsWithin_iff.mp (hn b)
    refine ⟨{c | c ≠ b → q c = 0}, hh, ?_⟩
    apply (finite_singleton b).subset
    rintro c ⟨hc, hsupport⟩
    by_contra hcb
    exact hsupport (hc hcb)

theorem ratioDivisor_apply (b : B) : ratioDivisor ho hc hs h b = q b := by
  rfl

theorem ratioDivisor_nonneg : 0 ≤ ratioDivisor ho hc hs h := by
  intro b
  exact (h b).nonneg

theorem floorDivisor_eq_floor (b : B) :
    floorDivisor ho hc hs h k b = ⌊(k : ℚ) * ratioDivisor ho hc hs h b⌋ := by
  rw [floorDivisor_apply, ratioDivisor_apply]
  exact Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg _) (h b).nonneg)

end ComplexGeometry.LineCocycle
