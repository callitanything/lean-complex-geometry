module

public import ComplexGeometry.Manifold.Meromorphic.ReducedFraction
public import ComplexGeometry.AnalyticSet.Hypersurface.LocalAssociation
import ComplexGeometry.Manifold.Meromorphic.FractionIdentity

/-!
# One change of frame for both terms of a reduced quotient
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] {x a : M} {f g : M → ℂ}

namespace MeromorphicFunction

open holomorphicGerms

variable {u v : ∀ y : M, meromorphicGerms E y}
variable {p q : M → ℂ}

theorem ReducedAt.denominator_dvd (h : ReducedAt E u f g x) (k : ReducedAt E u p q x) :
    ofFun h.second ∣ ofFun k.second := by
  have he : ofFun h.first * ofFun k.second = ofFun k.first * ofFun h.second :=
    (ofFun_eq_iff (h.first.mul k.second) (k.first.mul h.second)).mpr (h.represents.cross k.represents)
  exact h.relativelyPrime.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left _ _)

/-- Relative primality ensures that the factor of proportionality is a
unit even where all four values vanish. -/
theorem ReducedAt.exists_unit (h : ReducedAt E u f g x) (k : ReducedAt E u p q x) :
    ∃ w : M → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ w x ∧ w x ≠ 0 ∧
      (∀ᶠ y in 𝓝 x, q y = w y * g y) ∧ ∀ᶠ y in 𝓝 x, p y = w y * f y := by
  have he : ofFun h.first * ofFun k.second = ofFun k.first * ofFun h.second :=
    (ofFun_eq_iff (h.first.mul k.second) (k.first.mul h.second)).mpr (h.represents.cross k.represents)
  obtain ⟨v, hv⟩ := associated_of_dvd_dvd (h.denominator_dvd k) (k.denominator_dvd h)
  obtain ⟨w, hw, hwv⟩ := exists_rep v.val
  have hne : IsUnit (ofFun hw) := hwv.symm ▸ v.isUnit
  have hq : ofFun k.second = ofFun hw * ofFun h.second := by rw [hwv, mul_comm, hv]
  have hp : ofFun k.first = ofFun hw * ofFun h.first := by
    apply mul_right_cancel₀ h.nonzero
    rw [← he, hq, ← mul_assoc, mul_comm (ofFun h.first)]
  exact ⟨w, hw, (isUnit_iff _).mp hne,
    (ofFun_eq_iff k.second (hw.mul h.second)).mp hq,
    (ofFun_eq_iff k.first (hw.mul h.first)).mp hp⟩

theorem ReducedAt.associated_denominators (h : ReducedAt E u f g x)
    (k : ReducedAt E u p q x) : LocallyAssociatedAt E g q x := by
  obtain ⟨w, hw, hn, hq, _⟩ := h.exists_unit k
  exact ⟨w, hw, hn, hq⟩

end MeromorphicFunction

end ComplexGeometry
