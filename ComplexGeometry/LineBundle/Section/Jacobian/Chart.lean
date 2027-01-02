module

import ComplexGeometry.LineBundle.Section.Jacobian.Frame
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.Algebra.AlternatingForm.WeightedWedge
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
import ComplexGeometry.Manifold.Product.ProductDifferential

/-!
# The coordinate expression for three weighted sections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {H : LineCocycle E M ι}
  {x : M} {n : ℕ}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  (k : Basis (Fin 2) ℂ E) (s t : H.sections) (u : (H.power n).sections)

variable (H) in
/-- The line bundle of a Jacobian for weights one, one and `n`. -/
abbrev weightedJacobianLine (n : ℕ) : LineCocycle E M (M × ι) :=
  (canonicalLine E M).tensor (H.power ((n : ℤ) + 2))

theorem weightedJacobian_coeff {a : M} (hx : x ∈ (chartAt E a).source)
    (hi : x ∈ H.domain (H.indexAt a)) :
    (H.weightedJacobianLine n).coeff
      (fun x ↦ weightedWedge k n (s.val x) (t.val x) (u.val x)
      (sectionDifferential s x) (sectionDifferential t x) (sectionDifferential u x))
      ((H.weightedJacobianLine n).indexAt a) x =
    weightedWedge k n (H.coeff s.val (H.indexAt a) x) (H.coeff t.val (H.indexAt a) x) ((H.power n).coeff u.val (H.indexAt a) x)
      (chartDifferential E ℂ (H.coeff s.val (H.indexAt a)) a x) (chartDifferential E ℂ (H.coeff t.val (H.indexAt a)) a x)
      (chartDifferential E ℂ ((H.power n).coeff u.val (H.indexAt a)) a x) := by
  let T := (preferredToChart hx).symm.toLinearMap
  have he (p : M → ℂ) :
      chartDifferential E ℂ p a x = (modelDifferential E ℂ p x).comp T :=
    LinearMap.ext fun v ↦ chartDifferential_scalar (f := p) hx v
  rw [he, he, he,weightedWedge_comp,weightedWedge_coeff k s t u hi]
  change (T.det * H.factor (H.indexAt x) (H.indexAt a) x ^ ((n : ℤ) + 2)) *
    _ = T.det * (H.factor (H.indexAt x) (H.indexAt a) x ^ (n + 2) * _)
  rw [show (n : ℤ) + 2 = ((n + 2 : ℕ) : ℤ) by simp, zpow_natCast,mul_assoc]

end ComplexGeometry.LineCocycle
