module

public import ComplexGeometry.Surface.Elliptic.Discriminant.RegularDiscriminant
public import ComplexGeometry.Curve.Degree.NonpositiveDegree

/-!
# Degree and support of the discriminant divisor
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration.PeriodData

open LineCocycle CategoryTheory

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} {f : IsEllipticFibration E p} (D : f.PeriodData)

/-- The zero divisor of the extended section, including its multiplicities. -/
def discriminantDivisor : Function.locallyFinsupp B ℤ :=
  (D.R.power (-12)).zeroDivisor D.discriminant D.discriminant_ne_zero

theorem discriminantDivisor_nonneg : 0 ≤ D.discriminantDivisor :=
  (D.R.power (-12)).zeroDivisor_nonneg D.discriminant_ne_zero

theorem support_discriminantDivisor :
    Function.support D.discriminantDivisor = {b | D.discriminant.val b = 0} :=
  (D.R.power (-12)).support_zeroDivisor D.discriminant_ne_zero

theorem support_discriminantDivisor_subset :
    Function.support D.discriminantDivisor ⊆
      p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)} := by
  rw [D.support_discriminantDivisor]
  intro b hb
  by_contra hn
  apply D.discriminant_ne_zero_of_regular _ hb
  exact fun x hx ↦ Classical.byContradiction fun h ↦ hn ⟨x,h,hx⟩

theorem degree_discriminantDivisor :
    CurveDivisor.degree D.discriminantDivisor = 12 * structureEulerChar E X := by
  rw [discriminantDivisor,degree_zeroDivisor,degree_power,D.euler]
  ring

theorem euler_eq_zero_iff :
    structureEulerChar E X = 0 ↔ ∀ b, D.discriminant.val b ≠ 0 := by
  rw [D.euler,neg_eq_zero]
  constructor
  · intro hd
    exact nowhere_zero_of_degree_zero (by rw [degree_power,hd,mul_zero]) D.discriminant_ne_zero
  · intro h
    have ht : (D.R.power (-12)).IsTrivial := ⟨D.discriminant,h⟩
    have he := ht.degree_eq_zero
    rw [degree_power] at he
    omega

end ComplexGeometry.IsEllipticFibration.PeriodData
