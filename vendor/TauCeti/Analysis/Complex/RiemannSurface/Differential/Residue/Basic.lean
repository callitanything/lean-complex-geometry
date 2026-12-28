/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/RiemannSurface/Differential/Residue/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Divisor
public import TauCeti.Analysis.Contour.Residue.ChangeOfVariables

/-!
# The residue of a `1`-form

Let `ω` be a `1`-form on a Riemann surface `X`, written `ω = f(z) dz` in a chart `z` at a point
`x`. Its **residue** at `x` (`TauCeti.RiemannSurface.OneForm.residue`) is the residue of `f` at the
coordinate of `x`, the order-`(-1)` Laurent coefficient. The coefficient depends on the chart, but
the residue does not: changing to a chart `w` replaces `f(z)` by `f(z(w)) · dz/dw`, and the residue
of this pull-back is the residue of `f` by the change of variables formula for residues
(`TauCeti.Contour.residue_comp_mul_deriv`). So the residue may be computed in any chart of the
maximal atlas (`TauCeti.RiemannSurface.OneForm.residue_eq_of_mem_maximalAtlas`). Unlike the value
of a function, the residue is attached to the `1`-form `f(z) dz` and not to the function `f`. As
in the plane, it is defined at every isolated singularity of `ω`, removable, a pole or essential.

The residue is additive on `1`-forms with an isolated singularity at the point, such as meromorphic
ones, homogeneous, and vanishes where `ω` is holomorphic, in particular off the support of the
divisor of `ω` on a compact Riemann surface
(`TauCeti.RiemannSurface.OneForm.residue_eq_zero_of_notMem_support`). The differential of any
function has residue `0` (`TauCeti.RiemannSurface.OneForm.residue_mvfderiv`), and the
logarithmic differential `df / f` has residue the order of `f`
(`TauCeti.RiemannSurface.OneForm.residue_inv_smul_mvfderiv`). These are the local facts behind the
residue pairing of Serre duality and the vanishing of the degree of a principal divisor. On a
compact Riemann surface a `1`-form meromorphic everywhere has nonzero residue at only finitely many
points (`TauCeti.RiemannSurface.OneForm.finite_support_residue`).

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §9 (the residue of a meromorphic differential form and its independence of the chart).
* Rick Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter IV §1 (residues of meromorphic `1`-forms).
-/

public noncomputable section

open Filter Function IsManifold Set Topology

open scoped Manifold

namespace TauCeti.RiemannSurface.OneForm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ω η : OneForm X} {x : X}
  {e : OpenPartialHomeomorph X ℂ}

/-- The **residue** of a `1`-form `ω` at `x`: the residue of its coefficient in the preferred chart
at `x`, at the coordinate of `x`. Any chart of the maximal atlas at `x` gives the same value
(`TauCeti.RiemannSurface.OneForm.residue_eq_of_mem_maximalAtlas`). It is defined at every isolated
singularity of `ω`, and is the junk value `0` where the coefficient is not differentiable on any
punctured neighbourhood of the coordinate of `x`. -/
def residue (ω : OneForm X) (x : X) : ℂ :=
  Contour.residue (ω.coeff (chartAt ℂ x)) (chartAt ℂ x x)

theorem residue_def (ω : OneForm X) (x : X) :
    ω.residue x = Contour.residue (ω.coeff (chartAt ℂ x)) (chartAt ℂ x x) :=
  (rfl)

/-- A `1`-form meromorphic of nonnegative order at `x` has residue `0`. -/
@[simp]
theorem residue_eq_zero_of_order_nonneg (hω : ω.MeromorphicAt x) (h : 0 ≤ ω.order x) :
    ω.residue x = 0 :=
  Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg ((meromorphicAt_def ω x).1 hω)
    ((order_def ω x) ▸ h)

/-- A `1`-form holomorphic at `x` has residue `0`. -/
@[simp]
theorem HolomorphicAt.residue_eq_zero (h : ω.HolomorphicAt x) : ω.residue x = 0 :=
  residue_eq_zero_of_order_nonneg h.meromorphicAt h.order_nonneg

variable [IsManifold 𝓘(ℂ) 1 X]

/-- **Chart independence of the residue.** The residue of a `1`-form at `x` is the residue of its
coefficient in any chart of the maximal atlas at `x`. -/
theorem residue_eq_of_mem_maximalAtlas (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X) (hx : x ∈ e.source) :
    ω.residue x = Contour.residue (ω.coeff e) (e x) := by
  have hcx := mem_chart_source ℂ x
  have hψ := TauCeti.analyticAt_symm_trans (chart_mem_maximalAtlas x) he hcx hx
  have hψ' := TauCeti.deriv_symm_trans_ne_zero (chart_mem_maximalAtlas x) he hcx hx
  have hψx : (e ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = e x := by
    simp [(chartAt ℂ x).left_inv hcx]
  rw [residue_def, Contour.residue_congr_nhdsNE ((coeff_eventuallyEq ω he
    (chart_mem_maximalAtlas x) hx hcx).filter_mono nhdsWithin_le_nhds), ← hψx]
  exact Contour.residue_comp_mul_deriv hψ hψ'

section Compact

variable [CompactSpace X]

end Compact

variable {f : X → ℂ}

end TauCeti.RiemannSurface.OneForm
