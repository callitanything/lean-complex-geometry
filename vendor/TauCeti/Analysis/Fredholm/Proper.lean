/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Fredholm/Proper.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
public import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Topology.MetricSpace.Antilipschitz

/-!
# A map with upper semi-Fredholm derivative is proper near the point

A continuous map between infinite-dimensional Banach spaces need not be proper: a Fredholm linear
map with nonzero kernel has a noncompact fibre over zero. A map whose derivative at a point `a` is
closed-range with finite-dimensional complemented kernel — in particular, a **Fredholm**
operator — is nonetheless proper on a neighbourhood of `a`:

`∃ N ∈ 𝓝 a, ∀ L compact, N ∩ f ⁻¹' L is compact`.

This is Smale's local properness lemma, the geometric half of the input to the Sard--Smale theorem
(Smale, *An infinite dimensional version of Sard's theorem*, Amer. J. Math. 87 (1965), 861–866;
McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*, Appendix A). Its consequence
recorded here is that the preimage `f ⁻¹' L` of a compact set — in particular a level set
`f ⁻¹' {c}`, as occurs for moduli spaces defined by Fredholm equations — is a
**locally compact** space, even when its ambient Banach space is not locally compact.

The proof is quantitative rather than chart-theoretic. The a priori estimate
`ContinuousLinearMap.exists_projection_norm_le` supplies a continuous projection `P`
of `E` onto `ker f'` and a constant `C > 0` with `‖x‖ ≤ C * ‖f' x‖ + ‖P x‖`. On a small enough
closed ball `N` around `a`, strict differentiability turns this into the two-sided bound

`‖x - y‖ ≤ 2 * (C * ‖f x - f y‖) + 2 * ‖P x - P y‖`  for `x, y ∈ N`,

so the map `x ↦ (f x, P x)` is anti-Lipschitz on `N`. Its second component takes values in the
finite-dimensional space `ker f'`, where bounded sets have compact closure, so `x ↦ (f x, P x)`
sends `N ∩ f ⁻¹' L` into a compact box; being anti-Lipschitz, it reflects total boundedness, and
`N ∩ f ⁻¹' L` is totally bounded and closed, hence compact.

## Main declarations

* `HasStrictFDerivAt.exists_mem_nhds_forall_isCompact_inter_preimage`: local properness.
* `HasStrictFDerivAt.exists_mem_nhds_isCompact_inter_preimage_singleton`: an arbitrary fibre is
  compact near the point of differentiation.
* `TauCeti.locallyCompactSpace_preimage` and `TauCeti.locallyCompactSpace_preimage_singleton`: the
  preimage of a compact set, and in particular a level set, along which the derivative is Fredholm
  is locally compact.
* `ContinuousLinearMap.tendsto_subseq_of_isBounded`: for an upper semi-Fredholm operator, a bounded
  sequence with convergent image has a convergent subsequence.

At a regular point, the zero set of a Fredholm map is a manifold of dimension its index;
`TauCeti.Analysis.Fredholm.LevelSet.Basic` supplies those charts. Local properness complements
this description at singular points and makes the critical values of a Fredholm map locally
closed in the Sard--Smale argument.
-/

public section

namespace TauCeti

open Filter Metric Set Submodule Topology
open scoped NNReal

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
variable {f : E → F} {f' : E →L[𝕜] F} {a : E}

/-- **Local properness of a map with upper semi-Fredholm derivative.** If `f` is strictly
differentiable at `a` and its derivative there has closed range and finite-dimensional
complemented kernel, then `f` is proper on a neighbourhood `N` of `a`: the part of the preimage of
any compact set lying in `N` is compact.

Compare `ContinuousLinearMap.exists_projection_norm_le`, the linear estimate this is read off
from: the kernel direction, in which `f'` loses all control, is finite-dimensional, so the loss of
compactness it causes is harmless. -/
theorem _root_.HasStrictFDerivAt.exists_mem_nhds_forall_isCompact_inter_preimage
    (hf : HasStrictFDerivAt f f' a) (hclosed : IsClosed (f'.range : Set F))
    (hfinite : FiniteDimensional 𝕜 f'.ker) (hcompl : f'.ker.ClosedComplemented) :
    ∃ N ∈ 𝓝 a, ∀ L : Set F, IsCompact L → IsCompact (N ∩ f ⁻¹' L) := by
  obtain ⟨P, C, hC, _hPidemp, hPrange, hest⟩ :=
    f'.exists_projection_norm_le hclosed hcompl
  have hCpos : (0 : ℝ) < 2 * C := by linarith
  set ε : ℝ≥0 := ⟨(2 * C)⁻¹, inv_nonneg.2 hCpos.le⟩
  have hεcoe : (ε : ℝ) = (2 * C)⁻¹ := rfl
  have hεpos : 0 < ε := by
    rw [← NNReal.coe_pos, hεcoe]
    exact inv_pos.2 hCpos
  obtain ⟨s, hs, happ⟩ := hf.approximates_deriv_on_nhds (Or.inr hεpos)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hs
  set N : Set E := Metric.closedBall a (δ / 2)
  have hNs : N ⊆ s :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have happN : ApproximatesLinearOn f f' N ε := happ.mono_set hNs
  have hcontOn : ContinuousOn f N := happN.continuousOn
  have hPmem : ∀ x, P x ∈ f'.ker := by
    intro x
    rw [← hPrange]
    exact ⟨x, rfl⟩
  let _ : FiniteDimensional 𝕜 f'.ker := hfinite
  have : ProperSpace f'.ker := FiniteDimensional.proper 𝕜 f'.ker
  let Pker : E →L[𝕜] f'.ker := P.codRestrict f'.ker hPmem
  -- the two-sided bound on `N`
  have hCε : C * (ε : ℝ) = 1 / 2 := by rw [hεcoe]; field_simp
  have key : ∀ x ∈ N, ∀ y ∈ N,
      ‖x - y‖ ≤ 2 * (C * ‖f x - f y‖) + 2 * ‖Pker x - Pker y‖ := by
    intro x hx y hy
    have h := happN.one_sub_mul_norm_sub_le (P := P) hC.le (fun z _ ↦ hest z) hx hy
    rw [hCε] at h
    have hP : ‖Pker x - Pker y‖ = ‖P x - P y‖ := by
      -- `Pker` coerces back to `P`, since it is `P` with its codomain restricted to `f'.ker`
      simp only [Pker, ← Submodule.norm_coe, Submodule.coe_sub,
        ContinuousLinearMap.coe_codRestrict_apply]
    rw [hP]
    linarith
  refine ⟨N, Metric.closedBall_mem_nhds a (by linarith), fun L hL => ?_⟩
  -- the compact box the projection lands in
  let Kp := closure (Pker '' N)
  have hKpc : IsCompact Kp :=
    (Pker.lipschitzWith.isBounded_image Metric.isBounded_closedBall).isCompact_closure
  have hPN : ∀ x ∈ N, Pker x ∈ Kp := fun x hx => subset_closure ⟨x, hx, rfl⟩
  -- the anti-Lipschitz coordinate on `N`
  have hind : IsUniformInducing fun x : N => (f (x : E), Pker (x : E)) := by
    have hC2 : ((2 * C).toNNReal : ℝ) = 2 * C := Real.coe_toNNReal _ hCpos.le
    refine (AntilipschitzWith.prodMk_of_dist_le (f := N.domRestrict f) (g := N.domRestrict Pker)
      (A := (2 * C).toNNReal) (B := 2) fun x y ↦ ?_).isUniformInducing
      (happN.lipschitzWith.uniformContinuous.prodMk
        (Pker.lipschitzWith.uniformContinuous.comp uniformContinuous_subtypeVal))
    simpa only [Subtype.dist_eq, Set.domRestrict_apply, dist_eq_norm, hC2, NNReal.coe_ofNat,
      mul_assoc] using key x x.property y y.property
  -- total boundedness, then compactness
  have htb : TotallyBounded
      ((Subtype.val : N → E) '' (Subtype.val : N → E) ⁻¹' (f ⁻¹' L)) := by
    refine TotallyBounded.image ?_ uniformContinuous_subtypeVal
    refine (totallyBounded_preimage hind (hL.prod hKpc).totallyBounded).subset ?_
    exact fun x hx => ⟨hx, hPN (x : E) x.property⟩
  rw [Subtype.image_preimage_coe] at htb
  exact htb.isCompact_of_isClosed
    (hcontOn.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hL.isClosed)

end TauCeti
