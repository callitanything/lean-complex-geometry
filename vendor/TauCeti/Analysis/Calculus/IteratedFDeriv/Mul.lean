/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/IteratedFDeriv/Mul.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Orders of vanishing of products

A function vanishes to order `m` at `x` when its iterated derivatives of every order `i < m`
vanish at `x`. By the Leibniz rule, orders of vanishing add under multiplication: if `g` vanishes
to order `m` and `h` to order `n` at `x`, then `g * h` vanishes to order `m + n` at `x`. This is
the analytic half of the identification of the powers of the ideal of functions vanishing at a
point with the functions whose jets vanish there.

The same holds for the application `f y (g y)` of a family of continuous linear maps to a family
of vectors. Applied repeatedly through currying, it shows that a smooth family of multilinear maps
evaluated on `k` copies of the increment `y - x` vanishes to order `k` at `x`, the form in which
the remainder of Taylor's formula enters the coefficients of a local operator.

In particular a product `f₁ ⋯ fᵣ • u` of `r` functions vanishing at `x` with a map `u` vanishes to
order `r` at `x` (`TauCeti.iteratedFDeriv_prod_smul_eq_zero_of_lt`).

The Leibniz rule also bounds the derivatives of a finite product of functions by those of its
factors (`TauCeti.norm_iteratedFDeriv_prod_le_of_forall_le`).
-/

public section

namespace TauCeti

variable {𝕜 E F G A : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedRing A] [NormedAlgebra 𝕜 A]

/-- **Orders of vanishing add under application.** If the iterated derivatives of a family of
continuous linear maps `f` of order `i < m` and those of `g` of order `i < n` vanish at `x`, then
so do those of `y ↦ f y (g y)` of every order `k < m + n`. -/
theorem iteratedFDeriv_clm_apply_eq_zero_of_lt_add {f : E → F →L[𝕜] G} {g : E → F}
    {N : WithTop ℕ∞} {x : E} (hf : ContDiffAt 𝕜 N f x) (hg : ContDiffAt 𝕜 N g x) {m n k : ℕ}
    (hfx : ∀ i < m, iteratedFDeriv 𝕜 i f x = 0) (hgx : ∀ i < n, iteratedFDeriv 𝕜 i g x = 0)
    (hk : k < m + n) (hkN : k ≤ N) :
    iteratedFDeriv 𝕜 k (fun y ↦ f y (g y)) x = 0 := by
  -- Work on an open neighbourhood of `x` on which both factors are `C^k`.
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn hkN (by simp)
  obtain ⟨v, hv, hgv⟩ := hg.contDiffOn hkN (by simp)
  obtain ⟨s, hsuv, hs, hxs⟩ := mem_nhds_iff.mp (Filter.inter_mem hu hv)
  have hbound := norm_iteratedFDerivWithin_clm_apply (hfu.mono fun _ hy ↦ (hsuv hy).1)
    (hgv.mono fun _ hy ↦ (hsuv hy).2) hs.uniqueDiffOn hxs le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ hs hxs] at hbound
  refine norm_le_zero_iff.mp (hbound.trans ?_)
  -- Each Leibniz term has a factor `D^i f x` with `i < m` or `D^(k-i) g x` with `k - i < n`.
  refine (Finset.sum_eq_zero fun i hi ↦ ?_).le
  rw [Finset.mem_range] at hi
  rcases lt_or_ge i m with him | him
  · simp [hfx i him]
  · simp [hgx (k - i) (by omega)]

/-- **Orders of vanishing add under multiplication.** If the iterated derivatives of `g` of order
`i < m` and those of `h` of order `i < n` vanish at `x`, then so do those of `g * h` of every
order `k < m + n`. -/
theorem iteratedFDeriv_mul_eq_zero_of_lt_add {g h : E → A} {N : WithTop ℕ∞} {x : E}
    (hg : ContDiffAt 𝕜 N g x) (hh : ContDiffAt 𝕜 N h x) {m n k : ℕ}
    (hgx : ∀ i < m, iteratedFDeriv 𝕜 i g x = 0) (hhx : ∀ i < n, iteratedFDeriv 𝕜 i h x = 0)
    (hk : k < m + n) (hkN : k ≤ N) :
    iteratedFDeriv 𝕜 k (fun y ↦ g y * h y) x = 0 := by
  -- The product is the application of the left multiplications `y ↦ (g y * ·)` to `h`, and
  -- these vanish to the same order as `g`, up to the order `k` that matters.
  let L := ContinuousLinearMap.mul 𝕜 A
  refine iteratedFDeriv_clm_apply_eq_zero_of_lt_add (f := L ∘ g) (m := min m (k + 1))
    (L.contDiff.contDiffAt.comp x hg) hh (fun i hi ↦ ?_) hhx (by omega) hkN
  rw [L.iteratedFDeriv_comp_left hg (le_trans (by exact_mod_cast (by omega : i ≤ k)) hkN),
    hgx i (by omega)]
  ext
  simp

end TauCeti
