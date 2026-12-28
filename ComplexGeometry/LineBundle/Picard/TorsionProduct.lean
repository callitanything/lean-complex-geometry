module

public import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations
public import ComplexGeometry.LineBundle.Section.Compact
public import ComplexGeometry.LineBundle.Picard.Order

/-!
# Nonzero factors of a section of a torsion line
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  [CompactSpace M] [PreconnectedSpace M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections}

theorem IsTorsion.nowhere_zero_factors (h : (L.tensor K).IsTorsion)
    (hs : s ≠ 0) (ht : t ≠ 0) :
    (∀ x, s.val x ≠ 0) ∧ ∀ x, t.val x ≠ 0 := by
  have hh := h.nowhere_zero (tensorSections_ne_zero hs ht)
  constructor
  · intro x hx
    apply hh x
    change s.val x * t.val x = 0
    rw [hx, zero_mul]
  · intro x hx
    apply hh x
    change s.val x * t.val x = 0
    rw [hx, mul_zero]

theorem IsTorsion.nowhere_zero_power_factors {n : ℕ} (hn : 0 < n)
    (h : ((L.power n).tensor K).IsTorsion) (hs : s ≠ 0) (ht : t ≠ 0) :
    (∀ x, s.val x ≠ 0) ∧ ∀ x, t.val x ≠ 0 := by
  have hh := h.nowhere_zero_factors (powSection_ne_zero hs n) ht
  constructor
  · intro x hx
    apply hh.1 x
    change s.val x ^ n = 0
    rw [hx, zero_pow hn.ne']
  · exact hh.2

end ComplexGeometry.LineCocycle
