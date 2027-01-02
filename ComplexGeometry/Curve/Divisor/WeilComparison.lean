module

public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Sheaf
public import ComplexGeometry.Curve.Divisor.DivisorDegree

/-!
# Divisors as finite sums on compact curves

The local formalism of the line bundles also allows noncompact bases.
On a compact base the same coefficients give a finite divisor with the
same degree.
-/

public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

open CategoryTheory Opposite
open TauCeti.AlgebraicGeometry (WeilDivisor)
open TauCeti.RiemannSurface

variable {B : Type*} [TopologicalSpace B] [CompactSpace B]

/-- The finite divisor with the same coefficients on a compact base. -/
@[expose] def toWeil : Function.locallyFinsupp B ℤ ≃+ WeilDivisor B := by
  classical
  refine
    { toFun := fun D ↦ Finsupp.ofSupportFinite D D.finite_support
      invFun := fun D ↦ ⟨D, subset_univ _, fun z hz ↦ ⟨univ, univ_mem, ?_⟩⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_ }
  · apply (D.support.finite_toSet).subset
    intro b hb
    exact Finsupp.mem_support_iff.mpr hb.2
  · intro D
    apply Function.locallyFinsuppWithin.ext
    intro b
    rfl
  · intro D
    apply Finsupp.ext
    intro b
    rfl
  · intro D E
    apply Finsupp.ext
    intro b
    rfl

/-- The finite divisor has the same coefficient at every point. -/
@[simp] theorem toWeil_apply (D : Function.locallyFinsupp B ℤ) (b : B) :
    toWeil D b = D b := by
  rfl

/-- The inverse comparison preserves each coefficient. -/
@[simp] theorem toWeil_symm_apply (D : WeilDivisor B) (b : B) :
    toWeil.symm D b = D b := by
  rfl

/-- The finite and locally finite presentations have the same coefficientwise order. -/
theorem toWeil_le_iff (D E : Function.locallyFinsupp B ℤ) :
    toWeil D ≤ toWeil E ↔ D ≤ E := by
  rw [Finsupp.le_def, Function.locallyFinsuppWithin.le_def]
  simp only [toWeil_apply, Pi.le_def]

/-- The finite and locally finite presentations have the same degree. -/
@[simp] theorem degree_toWeil (D : Function.locallyFinsupp B ℤ) :
    WeilDivisor.degree (toWeil D) = degree D := by
  exact WeilDivisor.degree_ofSupportFinite D.finite_support

end ComplexGeometry.CurveDivisor
