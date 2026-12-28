/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Morse/Cell/Attachment.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.Morse.AdmissibleCharts
public import TauCeti.Geometry.Manifold.Morse.Deformation
public import TauCeti.Geometry.Manifold.Morse.HandleRetraction
public import TauCeti.Geometry.Manifold.Morse.MilnorFunction
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Morse.QuadraticHandle
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Topology.Homotopy.DeformationRetract
import TauCeti.Topology.OpenPartialHomeomorph.Basic

/-!
# Cell and handle attachment across a critical level

Let `f` be a smooth function on a boundaryless finite-dimensional manifold, and let `c` be a
critical value at which `f` has finitely many critical points, all nondegenerate, such that the
band `f⁻¹[c - δ, c + δ]` is compact for some `δ > 0`. Milnor's Theorem 3.2 says that passing the
level `c` attaches one cell at each of these critical points: for small `ε > 0`, the sublevel
`M_{c+ε} = {f ≤ c + ε}` deformation retracts onto the lower sublevel `M_{c-ε} = {f ≤ c - ε}` with
one `λ`-cell attached at each critical point of index `λ`.

The cells are explicit. In a normalized Morse chart `ψ` at a critical point of index `λ`,

`f = c - Σ_{j < λ} yⱼ² + Σ_{j ≥ λ} yⱼ²`,

and the cell is the disc `{‖y‖² ≤ ε, yⱼ = 0 for j ≥ λ}` of the negative coordinates, read in `M`.
Its boundary sphere lies on the level `f⁻¹(c - ε)`.

Following Milnor, write `u` for the negative and `v` for the positive coordinates of a chart. The
function `F = f - μ(‖u‖² + 2‖v‖²)` agrees with `f` outside the ellipsoids `‖u‖² + 2‖v‖² ≤ 2ε`,
where `μ` is a smooth nonincreasing cutoff with `μ = 2ε` on `[0, ε]` and `μ = 0` on `[2ε, ∞)`
(`TauCeti.exists_contDiff_antitone_cutoff`). It has the same sublevel `{F ≤ c + ε} = M_{c+ε}`.
When the band `f⁻¹[c - ε, c + ε]` is compact and its critical points lie in the charts, `F` has no
critical points in the band `F⁻¹[c - ε, c + ε]`: outside the ellipsoids it agrees with `f`, whose
critical points in the band are the chart centres
(`TauCeti.apply_eq_zero_of_mem_criticalPoints_of_mem_source`); along the positive directions `F`
strictly increases away from `v = 0`, and on `v = 0` it lies below `c - ε`. So `M_{c+ε}`
deformation retracts onto `{F ≤ c - ε}` (`TauCeti.exists_sublevelDeformation`), which in turn
retracts onto `M_{c-ε}` with the cells attached
(`TauCeti.exists_inter_sublevel_union_cells_deformation`), since lowering the positive coordinates
lowers `F`. The two retractions compose.

Milnor's Remark 3.3 refines this to a handle attachment, up to a diffeomorphism rather than a
homotopy. Since `F` has no critical points in the compact band, the descending flow of
`TauCeti.exists_diffeomorph_sublevel` is a diffeomorphism of `M` carrying `M_{c+ε} = {F ≤ c + ε}`
onto `{F ≤ c - ε}`, and the level `f⁻¹(c + ε)` onto `F⁻¹(c - ε)`. For a cutoff positive on
`(-∞, 2ε)`, the sublevel `{F ≤ c - ε}` is `M_{c-ε}` together with one handle in each chart, the
points of `{F ≤ c - ε}` on or above the level `f = c - ε` in Milnor's ellipsoid
`‖u‖² + 2‖v‖² ≤ 2ε`. In the coordinates `(u, v)` it is
Milnor's handle `TauCeti.quadraticHandle ε μ`, which is homeomorphic to `D^λ × D^(m-λ)` with its
attaching region `{f = c - ε}` carried onto `∂D^λ × D^(m-λ)` (`TauCeti.quadraticHandleHomeomorph`).
On the core `v = 0` this homeomorphism divides the coordinates by `√ε`
(`TauCeti.quadraticHandleMap_sqrt_smul_mk_zero`), so it carries the cell onto `D^λ × {0}`, the
point with coordinates `√ε • (w, 0)` going to `(w, 0)`.

## Main results

* `TauCeti.exists_sublevel_union_cells_deformation`: for normal-form charts with disjoint sources
  around the critical points of a compact band `f⁻¹[c - ε, c + ε]`, the sublevel `M_{c+ε}`
  strong deformation retracts onto its intersection with `M_{c-ε}` with the cells of the charts
  attached; for `0 ≤ ε` this is `M_{c-ε}` with the cells attached, and for `ε ≤ 0` the retraction
  is the identity.
* `TauCeti.IsMorse.exists_sublevel_union_cells_deformation`: **Milnor's cell attachment
  theorem** for a Morse function with a compact band around a critical value, with the charts and
  the width `ε₀` supplied by `TauCeti.IsMorse.exists_admissible_morseCharts`, valid for all
  smaller widths too.
* `TauCeti.exists_diffeomorph_sublevel_eq_union_handles`: for such charts, a diffeomorphism of `M`
  carries `M_{c+ε}` onto `M_{c-ε}` with one handle `D^λ × D^(m-λ)` attached in each chart, along
  `∂D^λ × D^(m-λ)`, whose core `D^λ × {0}` is the cell of the chart.
* `TauCeti.IsMorse.exists_diffeomorph_sublevel_eq_union_handles`: **Milnor's handle attachment
  theorem** for a Morse function with a compact band around a critical value.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2 and Remark 3.3.
-/

public section

noncomputable section

open Function Set Filter Topology Metric
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {n : ℕ} {f : M → ℝ} {c ε : ℝ}

section MilnorFunction

variable
  {ψ : ι → PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞}
  {k : ι → ℕ} {μ : ℝ → ℝ} {i : ι} {x : M}

/-- Milnor's function `f - μ(‖u‖² + 2‖v‖²)`, lowered in each chart `ψ i` and equal to `f` outside
the chart sources (`TauCeti.lowerOn`). Where `f` has the normal form `c - ‖u‖² + ‖v‖²` in the
chart, the argument `(3‖ψ i x‖² + (f x - c)) / 2` of `μ` is `‖u‖² + 2‖v‖²`. -/
private def milnorFunction [Fintype ι]
    (ψ : ι → PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞)
    (f : M → ℝ) (c : ℝ) (μ : ℝ → ℝ) : M → ℝ :=
  lowerOn (fun i ↦ (ψ i).source) (fun i y ↦ μ ((3 * ‖ψ i y‖ ^ 2 + (f y - c)) / 2)) f

variable [Fintype ι]

private theorem milnorFunction_of_mem (hψ : Pairwise (Disjoint on fun i ↦ (ψ i).source))
    (hx : x ∈ (ψ i).source) :
    milnorFunction ψ f c μ x = f x - μ ((3 * ‖ψ i x‖ ^ 2 + (f x - c)) / 2) :=
  lowerOn_of_mem hψ hx

private theorem milnorFunction_of_forall_notMem (hx : ∀ i, x ∉ (ψ i).source) :
    milnorFunction ψ f c μ x = f x :=
  lowerOn_of_forall_notMem hx

private theorem milnorFunction_le (hμ : ∀ r, 0 ≤ μ r) (x : M) : milnorFunction ψ f c μ x ≤ f x :=
  lowerOn_le (fun _ _ _ ↦ hμ _) x

variable (k) in
/-- In the coordinates `(u, v)` of a chart in which `f` has the normal form, `f` is
`c - ‖u‖² + ‖v‖²` and Milnor's function is `c - ‖u‖² + ‖v‖² - μ(‖u‖² + 2‖v‖²)`. -/
private theorem milnorFunction_symm_apply (hψ : Pairwise (Disjoint on fun i ↦ (ψ i).source))
    (hf : ∀ y ∈ (ψ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ i y j ^ 2)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ (ψ i).target) :
    f ((ψ i).toOpenPartialHomeomorph.symm z) =
        c + (-‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) z).1‖ ^ 2 +
          ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) z).2‖ ^ 2) ∧
      milnorFunction ψ f c μ ((ψ i).toOpenPartialHomeomorph.symm z) =
        c + (-‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) z).1‖ ^ 2 +
          ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) z).2‖ ^ 2) -
          μ (‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) z).1‖ ^ 2 +
            2 * ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) z).2‖ ^ 2) := by
  set φ := (ψ i).toOpenPartialHomeomorph
  have hx : φ.symm z ∈ (ψ i).source := φ.map_target hz
  have hψz : ψ i (φ.symm z) = z := φ.right_inv hz
  have hfz := hf _ hx
  rw [hψz, EuclideanSpace.sum_ite_neg_one_mul_sq_eq] at hfz
  refine ⟨hfz, ?_⟩
  rw [milnorFunction_of_mem hψ hx, hψz, hfz,
    ← EuclideanSpace.norm_fst_sumComplEquivProd_sq_add_norm_snd_sq
      (p := fun j : Fin n ↦ j.val < k i)]
  ring_nf

variable (hψ : Pairwise (Disjoint on fun i ↦ (ψ i).source))
  (hf : ∀ i, ∀ y ∈ (ψ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ i y j ^ 2)
include hψ hf

/-- `f` and Milnor's function at a chart point `x`, in the coordinates `(u, v)` given by
`EuclideanSpace.sumComplEquivProd` applied to `ψ i x`. -/
private theorem milnorFunction_of_mem_source (hx : x ∈ (ψ i).source) :
    f x = c + (-‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i x)).1‖ ^ 2 +
          ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i x)).2‖ ^ 2) ∧
      milnorFunction ψ f c μ x =
        c + (-‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i x)).1‖ ^ 2 +
          ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i x)).2‖ ^ 2) -
          μ (‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i x)).1‖ ^ 2 +
            2 * ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i)
              (ψ i x)).2‖ ^ 2) := by
  have h := milnorFunction_symm_apply k hψ (hf i) (μ := μ)
    ((ψ i).toOpenPartialHomeomorph.map_source hx)
  rwa [OpenPartialHomeomorph.left_inv _ hx] at h

/-- At a critical point `x` of Milnor's function in a chart, the positive coordinates `v` of `x`
vanish. Along the curve scaling `v` by `t`, Milnor's function is
`c - ‖u‖² + t²‖v‖² - μ(‖u‖² + 2t²‖v‖²)`, whose derivative `2‖v‖²(1 - 2μ')` at `t = 1` is
`0`, while `μ' ≤ 0`. -/
private theorem snd_eq_zero_of_mfderiv_milnorFunction_eq_zero (hμ : ContDiff ℝ ∞ μ)
    (hμa : Antitone μ) (hF : MDifferentiableAt I 𝓘(ℝ) (milnorFunction ψ f c μ) x)
    (hx : x ∈ (ψ i).source) (h0 : mfderiv I 𝓘(ℝ) (milnorFunction ψ f c μ) x = 0) :
    (EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i x)).2 = 0 := by
  set φ := (ψ i).toOpenPartialHomeomorph
  set e := EuclideanSpace.sumComplEquivProd ℝ fun j : Fin n ↦ j.val < k i
  set a := ‖(e (ψ i x)).1‖ ^ 2
  set b := ‖(e (ψ i x)).2‖ ^ 2
  -- The curve `γ` scales the positive coordinates of `x` by `t`.
  set L : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ e.symm ((e (ψ i x)).1, t • (e (ψ i x)).2)
  set γ : ℝ → M := fun t ↦ (ψ i).symm (L t)
  have hL1 : L 1 = ψ i x := by simp [L]
  have hLt : L 1 ∈ (ψ i).target := hL1 ▸ φ.map_source hx
  -- The inverse of the partial diffeomorphism `ψ i` is the inverse of `φ`: both are the inverse
  -- function of `ψ i`.
  have hγ1 : γ 1 = x := by
    simp only [γ, hL1]
    exact φ.left_inv hx
  -- `F ∘ γ` has derivative `0` at `1`, since `x = γ 1` is a critical point of `F`.
  rw [← hγ1] at hF h0
  have hd := (ψ i).hasDerivAt_comp_symm_of_mfderiv_eq_zero (by simp) (L := L)
    (e.symm.differentiableAt.comp _
      ((differentiableAt_const _).prodMk (differentiableAt_id.smul_const _))) hLt hF h0
  -- Explicitly, `F (γ t) = c - a + t² b - μ (a + 2 t² b)` near `t = 1`.
  have heq : milnorFunction ψ f c μ ∘ γ =ᶠ[𝓝 1]
      fun t ↦ c + (-a + t ^ 2 * b) - μ (a + 2 * (t ^ 2 * b)) := by
    filter_upwards [(e.symm.continuous.comp (continuous_const.prodMk (continuous_id.smul
      continuous_const))).continuousAt.preimage_mem_nhds ((ψ i).open_target.mem_nhds hLt)] with t ht
    simpa [L, e, γ, norm_smul, mul_pow] using (milnorFunction_symm_apply k hψ (hf i) (μ := μ) ht).2
  simpa [b] using eq_zero_of_hasDerivAt_add_sq_mul_sub_comp (a := a) (b := b) (C := c - a)
    (hμ.differentiable (by simp)) hμa (heq.trans (.of_eq (funext fun t ↦ by ring))) hd

/-- **Milnor's function has no critical points at chart points of the band.** At a critical
point in a chart, the positive coordinates vanish, and there Milnor's function is
`c - ‖u‖² - μ(‖u‖²) < c - ε`. -/
private theorem mfderiv_milnorFunction_ne_zero (hε : 0 < ε) (hμ : ContDiff ℝ ∞ μ)
    (hμa : Antitone μ) (hμ_nonneg : ∀ r, 0 ≤ μ r) (hμ_eq : ∀ r ≤ ε, μ r = 2 * ε)
    (hF : MDifferentiableAt I 𝓘(ℝ) (milnorFunction ψ f c μ) x) (hx : x ∈ (ψ i).source)
    (hxε : c - ε ≤ milnorFunction ψ f c μ x) :
    mfderiv I 𝓘(ℝ) (milnorFunction ψ f c μ) x ≠ 0 := by
  intro h0
  have hv := snd_eq_zero_of_mfderiv_milnorFunction_eq_zero hψ hf hμ hμa hF hx h0
  rw [(milnorFunction_of_mem_source hψ hf (μ := μ) hx).2, hv, norm_zero] at hxε
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hxε
  set a := ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i x)).1‖ ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  rcases le_or_gt a ε with h | h
  · rw [hμ_eq a h] at hxε
    linarith
  · linarith [hμ_nonneg a]

/-- Scaling the positive coordinates of a chart point inside the ball of radius `√(2ε)` by a
factor in `[0, 1]` does not increase Milnor's function. -/
private theorem milnorFunction_symm_scale_le (hμa : Antitone μ)
    (hball : closedBall 0 √(2 * ε) ⊆ (ψ i).target) (hx : x ∈ (ψ i).source)
    (hxε : ‖ψ i x‖ ≤ √(2 * ε)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    milnorFunction ψ f c μ ((ψ i).toOpenPartialHomeomorph.symm
      (WithLp.toLp 2 fun j ↦ if j.val < k i then ψ i x j else s * ψ i x j)) ≤
      milnorFunction ψ f c μ x := by
  set e := EuclideanSpace.sumComplEquivProd ℝ fun j : Fin n ↦ j.val < k i
  rw [← EuclideanSpace.sumComplEquivProd_symm_smul_snd]
  have hw : e.symm ((e (ψ i x)).1, s • (e (ψ i x)).2) ∈ (ψ i).target :=
    hball (mem_closedBall_zero_iff.2 ((EuclideanSpace.norm_sumComplEquivProd_symm_smul_snd_le _
      ((Real.norm_of_nonneg hs.1).trans_le hs.2)).trans hxε))
  rw [(milnorFunction_symm_apply k hψ (hf i) (μ := μ) hw).2,
    (milnorFunction_of_mem_source hψ hf (μ := μ) hx).2]
  simp only [e, ContinuousLinearEquiv.apply_symm_apply, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.1 hs.2
  have hμle := hμa (show ‖(e (ψ i x)).1‖ ^ 2 + 2 * (s ^ 2 * ‖(e (ψ i x)).2‖ ^ 2) ≤
    ‖(e (ψ i x)).1‖ ^ 2 + 2 * ‖(e (ψ i x)).2‖ ^ 2 by nlinarith)
  nlinarith

/-- Milnor's function lies below `c - ε` on the cell `{‖y‖² ≤ ε, yⱼ = 0 for j ≥ k i}` of a
chart. -/
private theorem milnorFunction_le_of_mem_cell (hμ_eq : ∀ r ≤ ε, μ r = 2 * ε)
    (hx : x ∈ (ψ i).source) (hxε : ‖ψ i x‖ ^ 2 ≤ ε)
    (hxv : ∀ j : Fin n, k i ≤ j.val → ψ i x j = 0) :
    milnorFunction ψ f c μ x ≤ c - ε := by
  obtain ⟨hu, hv⟩ := EuclideanSpace.norm_fst_sumComplEquivProd_sq_le_and_snd_eq_zero_iff.2
    ⟨hxε, fun j hj ↦ hxv j (not_lt.1 hj)⟩
  rw [(milnorFunction_of_mem_source hψ hf (μ := μ) hx).2, hv, norm_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  rw [hμ_eq _ hu]
  linarith [sq_nonneg ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i)
    (ψ i x)).1‖]

variable (hμ₀ : ∀ r, 2 * ε ≤ r → μ r = 0)
include hμ₀

/-- Outside the ball of radius `√(2ε)` of a chart, Milnor's function agrees with `f`. -/
private theorem milnorFunction_eq_of_sqrt_lt (hx : x ∈ (ψ i).source) (hxε : √(2 * ε) < ‖ψ i x‖) :
    milnorFunction ψ f c μ x = f x := by
  obtain ⟨hfx, hFx⟩ := milnorFunction_of_mem_source hψ hf (μ := μ) hx
  -- Outside the ball, `‖u‖² + 2‖v‖² ≥ ‖u‖² + ‖v‖² = ‖ψ i x‖² > 2ε`.
  have h := EuclideanSpace.norm_fst_sumComplEquivProd_sq_add_norm_snd_sq
    (p := fun j : Fin n ↦ j.val < k i) (ψ i x)
  have h2 : 2 * ε < ‖ψ i x‖ ^ 2 := Real.lt_sq_of_sqrt_lt hxε
  rw [hFx, hfx, hμ₀ _ (by nlinarith [sq_nonneg ‖(EuclideanSpace.sumComplEquivProd ℝ
    (fun j : Fin n ↦ j.val < k i) (ψ i x)).2‖]), sub_zero]

omit [Fintype ι] in
/-- Each lowering term of Milnor's function vanishes in its chart outside the image of the closed
ball of radius `√(2ε)`. -/
private theorem eqOn_zero_of_notMem_image [Finite ι] (i : ι) :
    EqOn (fun y ↦ μ ((3 * ‖ψ i y‖ ^ 2 + (f y - c)) / 2)) 0
      ((ψ i).source \ (ψ i).toOpenPartialHomeomorph.symm '' closedBall 0 √(2 * ε)) := by
  have := Fintype.ofFinite ι
  rintro y ⟨hys, hy⟩
  have hlt : √(2 * ε) < ‖ψ i y‖ := by
    by_contra h
    exact hy ⟨ψ i y, mem_closedBall_zero_iff.2 (not_lt.1 h),
      (ψ i).toOpenPartialHomeomorph.left_inv hys⟩
  have h := milnorFunction_of_mem (f := f) (c := c) (μ := μ) hψ hys
  rwa [milnorFunction_eq_of_sqrt_lt hψ hf hμ₀ hys hlt, eq_comm, sub_eq_self] at h

variable (hball : ∀ i, closedBall 0 √(2 * ε) ⊆ (ψ i).target)
include hball

variable [T2Space M]

omit [Fintype ι] hψ hf hμ₀ in
/-- The image of the closed ball of radius `√(2ε)` of a chart is closed, as the ball is compact. -/
private theorem isClosed_image_closedBall (i : ι) :
    IsClosed ((ψ i).toOpenPartialHomeomorph.symm '' closedBall 0 √(2 * ε)) :=
  (ψ i).toOpenPartialHomeomorph.isClosed_image_symm_of_isCompact (isCompact_closedBall _ _)
    (hball i)

/-- **Milnor's function is smooth.** -/
private theorem contMDiff_milnorFunction (hfs : ContMDiff I 𝓘(ℝ) ∞ f) (hμ : ContDiff ℝ ∞ μ) :
    ContMDiff I 𝓘(ℝ) ∞ (milnorFunction ψ f c μ) :=
  contMDiff_lowerOn (eqOn_zero_of_notMem_image hψ hf hμ₀)
    (isClosed_image_closedBall hball) (fun i ↦ (ψ i).open_source)
    (fun i ↦ ((ψ i).toOpenPartialHomeomorph.mapsTo_symm.mono_left (hball i)).image_subset) hfs
    fun i ↦
    -- `μ ((3 s + (t - c)) / 2)` is a smooth function of `(s, t) = (‖ψ i y‖², f y)`.
    have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ μ ((3 * p.1 + (p.2 - c)) / 2) :=
      hμ.comp (by fun_prop)
    hg.contMDiff.comp_contMDiffOn (((contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn
      (ψ i).contMDiffOn).prodMk_space hfs.contMDiffOn)

omit hball [T2Space M] in
/-- Milnor's function has the same sublevel `{F ≤ c + ε}` as `f`: inside Milnor's ellipsoid
`‖u‖² + 2‖v‖² < 2ε` of a chart, `f = c - ‖u‖² + ‖v‖² < c + ε`. -/
private theorem setOf_milnorFunction_le (hμ_nonneg : ∀ r, 0 ≤ μ r) :
    {x | milnorFunction ψ f c μ x ≤ c + ε} = {x | f x ≤ c + ε} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ (milnorFunction_le hμ_nonneg x).trans hx⟩
  by_cases hxs : ∃ i, x ∈ (ψ i).source
  · obtain ⟨i, hi⟩ := hxs
    obtain ⟨hfx, hFx⟩ := milnorFunction_of_mem_source hψ hf (μ := μ) hi
    set a := ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i x)).1‖ ^ 2
    set b := ‖(EuclideanSpace.sumComplEquivProd ℝ (fun j : Fin n ↦ j.val < k i) (ψ i x)).2‖ ^ 2
    rcases le_or_gt (2 * ε) (a + 2 * b) with h | h
    · rw [mem_ofPred_eq, hFx, hμ₀ _ h, sub_zero, ← hfx] at hx
      exact hx
    · have ha : 0 ≤ a := sq_nonneg _
      rw [mem_ofPred_eq, hfx]
      linarith
  · rwa [mem_ofPred_eq, milnorFunction_of_forall_notMem (not_exists.1 hxs)] at hx

omit hball [T2Space M] in
/-- A point with `F ≤ c - ε` outside the balls of radius `√(2ε)` of the charts lies in the lower
sublevel `{f ≤ c - ε}`. -/
private theorem le_of_milnorFunction_le (hx : milnorFunction ψ f c μ x ≤ c - ε)
    (hxε : ∀ i, x ∈ (ψ i).source → √(2 * ε) < ‖ψ i x‖) : f x ≤ c - ε := by
  by_cases hxs : ∃ i, x ∈ (ψ i).source
  · obtain ⟨i, hi⟩ := hxs
    rwa [← milnorFunction_eq_of_sqrt_lt hψ hf hμ₀ hi (hxε i hi)]
  · rwa [← milnorFunction_of_forall_notMem (f := f) (c := c) (μ := μ) (not_exists.1 hxs)]

/-- Milnor's function has no critical points in the band `F⁻¹[c - ε, c + ε]`, provided the
critical points of `f` in the band `f⁻¹[c - ε, c + ε]` lie in the chart sources. -/
private theorem mfderiv_milnorFunction_ne_zero_of_mem_Icc
    (hε : 0 < ε) (hfs : ContMDiff I 𝓘(ℝ) ∞ f) (hμ : ContDiff ℝ ∞ μ) (hμa : Antitone μ)
    (hμ_nonneg : ∀ r, 0 ≤ μ r) (hμ_eq : ∀ r ≤ ε, μ r = 2 * ε)
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ i, (ψ i).source)
    (h₁ : c - ε ≤ milnorFunction ψ f c μ x) (h₂ : milnorFunction ψ f c μ x ≤ c + ε) :
    mfderiv I 𝓘(ℝ) (milnorFunction ψ f c μ) x ≠ 0 := by
  by_cases hxs : ∃ i, x ∈ (ψ i).source
  · obtain ⟨i, hi⟩ := hxs
    exact mfderiv_milnorFunction_ne_zero hψ hf hε hμ hμa hμ_nonneg hμ_eq
      ((contMDiff_milnorFunction hψ hf hμ₀ hball hfs hμ).mdifferentiableAt (by simp)) hi h₁
  · exact mfderiv_lowerOn_ne_zero_of_forall_notMem (eqOn_zero_of_notMem_image hψ hf hμ₀)
      (isClosed_image_closedBall hball)
      (fun i ↦ ((ψ i).toOpenPartialHomeomorph.mapsTo_symm.mono_left (hball i)).image_subset) hcrit
      (not_exists.1 hxs) ⟨h₁, h₂⟩

end MilnorFunction

section CellAttachment

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]

/-- **Cell attachment in disjoint Morse charts.** Let `f` be smooth, and let `ψ i` be charts of
`M` with pairwise disjoint sources, each containing the closed ball of radius `√(2ε)` about `0`
in its target, in which `f = c - Σ_{j < k i} yⱼ² + Σ_{j ≥ k i} yⱼ²`. Suppose the band
`f⁻¹[c - ε, c + ε]` is compact and its critical points lie in the chart sources. The cell of the
chart `ψ i` is the disc `{‖y‖² ≤ ε, yⱼ = 0 for j ≥ k i}` of the first `min (k i) n` coordinates,
read in `M`.

Then the intersection with `{f ≤ c + ε}` of the lower sublevel `{f ≤ c - ε}` with these cells
attached is a strong deformation retract of `{f ≤ c + ε}`: there is a retraction of
`{f ≤ c + ε}` onto it, and a homotopy in `{f ≤ c + ε}` from this retraction to the identity which
fixes it pointwise. For `0 ≤ ε` the cells lie in `{f ≤ c}`, so the intersection does not change
the retract: it is the lower sublevel with the cells attached. For `ε ≤ 0` the sublevel
`{f ≤ c + ε}` lies in `{f ≤ c - ε}`, and the retraction is the identity. -/
theorem exists_sublevel_union_cells_deformation [Finite ι] (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (ψ : ι → PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞)
    (hψ : Pairwise (Disjoint on fun i ↦ (ψ i).source)) (k : ι → ℕ)
    (hball : ∀ i, closedBall 0 √(2 * ε) ⊆ (ψ i).target)
    (hf : ∀ i, ∀ y ∈ (ψ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ i y j ^ 2)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ i, (ψ i).source) :
    ∃ r : C({x | f x ≤ c + ε}, ↥({x | f x ≤ c + ε} ∩ ({x | f x ≤ c - ε} ∪
        ⋃ i, (ψ i).source ∩ ψ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k i ≤ j.val → y j = 0}))),
      (∀ x, r (ContinuousMap.inclusion inter_subset_left x) = x) ∧
      Nonempty (((ContinuousMap.inclusion inter_subset_left).comp r).HomotopyRel
        (ContinuousMap.id _) {x | (x : M) ∈ {x | f x ≤ c - ε} ∪
          ⋃ i, (ψ i).source ∩ ψ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k i ≤ j.val → y j = 0}}) := by
  rcases le_or_gt ε 0 with hε | hε
  · -- For `ε ≤ 0` the sublevel `{f ≤ c + ε}` lies in `{f ≤ c - ε}`, so the retraction is trivial.
    have hsub : ∀ x : {x | f x ≤ c + ε}, (x : M) ∈ {x | f x ≤ c - ε} ∪
        ⋃ i, (ψ i).source ∩ ψ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k i ≤ j.val → y j = 0} :=
      -- `x.2 : (x : M) ∈ {x | f x ≤ c + ε}` is the inequality `f x ≤ c + ε` by the definition of
      -- membership in a set-builder set.
      fun x ↦ Or.inl (le_trans (b := c + ε) x.property (by linarith))
    exact ⟨⟨fun x ↦ ⟨x.val, x.property, hsub x⟩, continuous_subtypeVal.subtype_mk _⟩, fun x ↦ rfl,
      ⟨ContinuousMap.HomotopyRel.refl _ _⟩⟩
  have := Fintype.ofFinite ι
  -- Milnor's cutoff, equal to `2ε` on `(-∞, ε]` and to `0` on `[2ε, ∞)`.
  obtain ⟨μ, hμ, hμa, hμ_nonneg, hμ₀, hμ_eq, -⟩ :=
    exists_contDiff_antitone_cutoff (by linarith : ε < 2 * ε) (by positivity : 0 ≤ 2 * ε)
  set F := milnorFunction ψ f c μ
  set S := {x | f x ≤ c - ε} ∪
    ⋃ i, (ψ i).source ∩ ψ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k i ≤ j.val → y j = 0}
  have hFs : ContMDiff I 𝓘(ℝ) ∞ F := contMDiff_milnorFunction hψ hf hμ₀ hball hfs hμ
  have hX : {x | F x ≤ c + ε} = {x | f x ≤ c + ε} := setOf_milnorFunction_le hψ hf hμ₀ hμ_nonneg
  have hSY : S ⊆ {x | F x ≤ c - ε} :=
    union_subset (fun x hx ↦ (milnorFunction_le hμ_nonneg x).trans hx) <| iUnion_subset
      fun i x ⟨hxi, hxε, hxv⟩ ↦ milnorFunction_le_of_mem_cell hψ hf hμ_eq hxi hxε hxv
  have hab : c - ε ≤ c + ε := by linarith
  have hYX : {x | F x ≤ c - ε} ⊆ {x | F x ≤ c + ε} := fun _ hx ↦ le_trans hx hab
  have hFcompact : IsCompact (F ⁻¹' Icc (c - ε) (c + ε)) :=
    hcompact.of_isClosed_subset (isClosed_Icc.preimage hFs.continuous) fun x hx ↦
      ⟨hx.1.trans (milnorFunction_le hμ_nonneg x), (Set.ext_iff.1 hX x).1 hx.2⟩
  -- `{F ≤ c + ε}` retracts onto `{F ≤ c - ε}`, as `F` has no critical points in the compact band,
  -- which retracts onto `S`, as lowering the positive coordinates of a chart lowers `F`. The charts
  -- enter through their open partial homeomorphisms, with the same source and forward map.
  exact hX ▸ ContinuousMap.HomotopicRel.exists_inter_deformation_trans hYX
    (inter_subset_right.trans hSY)
    (sublevelInclusion_eq_inclusion F hab ▸ exists_sublevelDeformation hFs hab hFcompact fun _ ↦
      mfderiv_milnorFunction_ne_zero_of_mem_Icc hψ hf hμ₀ hball hε hfs hμ hμa hμ_nonneg hμ_eq hcrit)
    (exists_inter_sublevel_union_cells_deformation
      (fun i ↦ (ψ i).toOpenPartialHomeomorph) hψ k hball hf (X := {x | F x ≤ c - ε})
      (fun _ ↦ le_of_milnorFunction_le hψ hf hμ₀)
      (fun i x hx hxε s hs ↦
        (milnorFunction_symm_scale_le hψ hf hμa (hball i) hx.2 hxε hs).trans hx.1))

/-- **Milnor's cell attachment theorem.** Let `f` be a Morse function on a Hausdorff manifold whose
band `f⁻¹[c - δ, c + δ]` is compact, for some `0 < δ`. Then there are a width `0 < ε₀ ≤ δ` and
normalized Morse charts `ψ p` with pairwise disjoint sources, indexed by the critical points `p`
on the level `f⁻¹(c)`, with `ψ p p = 0`, with the closed ball of radius `√(2ε₀)` in the target of
`ψ p`, and in which `f = c - Σ_{i < λ} yᵢ² + Σ_{i ≥ λ} yᵢ²`, where `λ` is the Morse index of `f`
at `p`. For every width `0 < ε ≤ ε₀`, the cell at `p` is the disc
`{‖y‖² ≤ ε, yᵢ = 0 for i ≥ λ}` of its negative coordinates, read in `M` through `ψ p`.

The lower sublevel `{f ≤ c - ε}` with these cells attached is a strong deformation retract of
`{f ≤ c + ε}`, for every such `ε`: there is a retraction of `{f ≤ c + ε}` onto it, and a
homotopy in `{f ≤ c + ε}` from this retraction to the identity which fixes it pointwise. -/
theorem IsMorse.exists_sublevel_union_cells_deformation (hf : IsMorse I f) {δ : ℝ} (hδ : 0 < δ)
    (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    ∃ ε₀, 0 < ε₀ ∧ ε₀ ≤ δ ∧
      ∃ ψ : ↥(criticalPoints I f ∩ f ⁻¹' {c}) →
          PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
            (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
        Pairwise (Disjoint on fun p ↦ (ψ p).source) ∧
        (∀ p, ↑p ∈ (ψ p).source ∧ ψ p p = 0 ∧ closedBall 0 √(2 * ε₀) ⊆ (ψ p).target ∧
          ∀ y ∈ (ψ p).source,
            f y = c + ∑ i, (if i.val < manifoldMorseIndex I f p then -1 else 1) * ψ p y i ^ 2) ∧
        ∀ ε, 0 < ε → ε ≤ ε₀ →
        ∃ r : C({x | f x ≤ c + ε}, ↥({x | f x ≤ c + ε} ∩ ({x | f x ≤ c - ε} ∪
            ⋃ p, (ψ p).source ∩ ψ p ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧
              ∀ i : Fin (Module.finrank ℝ E), manifoldMorseIndex I f p ≤ i.val → y i = 0}))),
          (∀ x, r (ContinuousMap.inclusion inter_subset_left x) = x) ∧
          Nonempty (((ContinuousMap.inclusion inter_subset_left).comp r).HomotopyRel
            (ContinuousMap.id _) {x | (x : M) ∈ {x | f x ≤ c - ε} ∪
              ⋃ p, (ψ p).source ∩ ψ p ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧
                ∀ i : Fin (Module.finrank ℝ E), manifoldMorseIndex I f p ≤ i.val → y i = 0}}) := by
  obtain ⟨_, ε₀, hε₀, hε₀δ, ψ, hψ, hψ₀, hball, hψf, hband, hcrit⟩ :=
    hf.exists_morseCharts_of_isCompact hδ hcompact
  refine ⟨ε₀, hε₀, hε₀δ, ψ, hψ, fun p ↦ ⟨(hψ₀ p).1, (hψ₀ p).2, hball p, hψf p⟩,
    fun ε hε hεε₀ ↦ TauCeti.exists_sublevel_union_cells_deformation hf.contMDiff ψ hψ _
      (fun p ↦ (closedBall_subset_closedBall (Real.sqrt_le_sqrt (by linarith))).trans (hball p))
      hψf
      (hband.of_isClosed_subset (isClosed_Icc.preimage hf.contMDiff.continuous)
        (preimage_mono (Icc_subset_Icc (by linarith) (by linarith))))
      fun x hx ↦ hcrit ⟨hx.1, Icc_subset_Icc (by linarith) (by linarith) hx.2⟩⟩

end CellAttachment

end TauCeti
