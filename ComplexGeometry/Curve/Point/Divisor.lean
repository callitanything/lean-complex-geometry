module

public import ComplexGeometry.Curve.Divisor.DivisorDegree
public import ComplexGeometry.Curve.Divisor.Section.EffectiveDivisor
public import ComplexGeometry.Curve.Point.Section

/-!
# Induction on a signed divisor by adding and subtracting points

On a compact space every locally finite divisor has finite support.
On a smooth curve the canonical section of the point divisor has a
single simple zero.
-/

public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology Classical

namespace ComplexGeometry.CurveDivisor

variable {B : Type*} [TopologicalSpace B]

/-- A single point with multiplicity one. -/
@[expose] def point (b : B) : Function.locallyFinsupp B ℤ :=
  Function.locallyFinsuppWithin.single b 1

/-- A point with multiplicity one is an effective divisor. -/
theorem point_nonneg (b : B) : 0 ≤ point b := by
  intro x
  simp [point, Function.locallyFinsuppWithin.single_apply]
  split_ifs <;> simp

/-- A point with multiplicity one has degree one. -/
@[simp] theorem degree_point [CompactSpace B] (b : B) : degree (point b) = 1 := by
  exact degree_single b 1

@[elab_as_elim] theorem induction_on [CompactSpace B] {P : Function.locallyFinsupp B ℤ → Prop}
    (D : Function.locallyFinsupp B ℤ) (zero : P 0)
    (add : ∀ A b, P A → P (A + point b)) (sub : ∀ A b, P A → P (A - point b)) : P D := by
  have hshift (b : B) (n : ℤ) : ∀ A, P A → P (A + n • point b) := by
    induction n using Int.induction_on with
    | zero =>
      intro A hA
      simpa using hA
    | succ n ih =>
      intro A hA
      simpa only [add_zsmul, one_zsmul, add_assoc] using add (A + (n : ℤ) • point b) b (ih A hA)
    | pred n ih =>
      intro A hA
      simpa only [sub_eq_add_neg, add_zsmul, neg_zsmul, one_zsmul, add_assoc] using sub (A + (-(n : ℤ)) • point b) b (ih A hA)
  have hsingle (b : B) : Function.locallyFinsuppWithin.single b (D b) = (D b) • point b := by
    ext x
    by_cases hx : x = b
    · subst x
      simp [point, Function.locallyFinsuppWithin.single_apply]
    · simp [point, Function.locallyFinsuppWithin.single_apply, hx]
  have hsum : ∀ (t : Finset B) A, P A →
      P (A + ∑ b ∈ t, Function.locallyFinsuppWithin.single b (D b)) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro A hA
      simpa using hA
    | @insert b t hb ih =>
      intro A hA
      rw [Finset.sum_insert hb, hsingle b]
      have hh := hshift b (D b) (A + ∑ c ∈ t, Function.locallyFinsuppWithin.single c (D c)) (ih A hA)
      convert hh using 1; simp only [add_comm, add_left_comm]
  have hh := hsum D.finite_support.toFinset 0 zero
  rw [Function.locallyFinsuppWithin.sum_apply_smul_single_eq_self_on_univ D.finite_support] at hh
  simpa using hh

variable [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

theorem isPointSection (b : B) :
    LineCocycle.IsPointSection (canonicalSection (point b) (point_nonneg b)) b := by
  refine ⟨?_, ?_⟩
  · rw [vanishingOrder_canonicalSection]
    simp [point, Function.locallyFinsuppWithin.single_apply]
  · intro x hx
    change (if point b x = 0 then (1 : ℂ) else 0) ≠ 0
    simp [point, Function.locallyFinsuppWithin.single_apply, hx]

end ComplexGeometry.CurveDivisor
