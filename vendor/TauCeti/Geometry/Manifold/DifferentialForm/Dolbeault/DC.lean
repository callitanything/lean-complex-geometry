/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/DifferentialForm/Dolbeault/DC.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic

/-!
# The real operator dᶜ on complex-valued forms

We use the normalization `dᶜ = i (∂bar - ∂)`, hence `ddᶜ = 2i ∂∂bar` on a complex
manifold. The operator is complex linear on the existing smooth-form carrier. It commutes
with conjugation, so preserves real forms, and is natural under smooth pseudoholomorphic
pullback. Its definition and naturality work for almost complex structures. The square-zero
and anticommutation identities assume `d = ∂ + ∂bar` in two consecutive degrees, and
specialize to complex manifolds using the complex-manifold Dolbeault identities.

These formulas fix the sign and factor used in potentials for fundamental forms and in
Kähler commutator identities. No metric or compactness assumption is involved.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Sections 1.3 and 3.1.
  Here the normalization of dᶜ is explicitly the one displayed above.
-/

public section

noncomputable section

open scoped Manifold ContDiff ComplexConjugate

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℂ F] {k : ℕ}

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M)

/-- The complex-linear operator `dᶜ = i (∂bar - ∂)` on smooth forms. -/
def dC : SmoothForm I M F k →ₗ[ℂ] SmoothForm I M F (k + 1) :=
  Complex.I • (J.delBar - J.del)

/-- The normalization of `dᶜ` on each form. -/
theorem dC_apply (φ : SmoothForm I M F k) :
    J.dC φ = Complex.I • (J.delBar φ - J.del φ) := (rfl)

/-- **`dᶜ` on functions.** For every almost complex structure `J` and every smooth function `f`,
`dᶜ f(v) = -df(J v)`. -/
theorem dC_apply_apply (f : SmoothForm I M F 0) (x : M) (v : TangentSpace I x) :
    (J.dC f).val x ![v] = -mvfderiv I (fun y ↦ f.val y 0) x (J x v) := by
  simp only [dC_apply, SmoothForm.smul_toRoughForm, AddSubgroupClass.coe_sub, Pi.smul_apply,
    Pi.sub_apply, FunLike.coe_smul, FunLike.coe_sub,
    J.del_apply_apply, J.delBar_apply_apply]
  match_scalars
  · ring
  · linear_combination Complex.I_mul_I

section Coefficients

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {L : F →L[ℝ] G}

end Coefficients

section Pullback

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {J' : SmoothAlmostComplexStructure I' M'} {u : M → M'}

end Pullback

section DelAddDelBar

variable {J}
  (hd : ∀ φ : SmoothForm I M F k, mextDerivₗ I k φ = J.del φ + J.delBar φ)
  (hd' : ∀ φ : SmoothForm I M F (k + 1), mextDerivₗ I (k + 1) φ = J.del φ + J.delBar φ)
include hd hd'

end DelAddDelBar

end SmoothAlmostComplexStructure

section ComplexManifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℂ, V) ∞ N]

open scoped TauCeti.ComplexManifold
open SmoothAlmostComplexStructure

end ComplexManifold

end TauCeti
