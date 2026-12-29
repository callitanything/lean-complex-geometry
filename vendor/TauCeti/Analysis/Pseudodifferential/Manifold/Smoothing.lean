/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/Manifold/Smoothing.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol
import TauCeti.Algebra.GroupWithZero.Indicator
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Pseudodifferential.CoordinateChange.Chart
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Topology.Compactness.Compact

/-!
# Smoothing operators and pseudolocality on a manifold

Let `M` be a manifold modelled on `ℝⁿ`. The **operators of order `-∞`** on `M` are the
operators that are classical pseudodifferential operators of every real order
(`TauCeti.smoothingPseudodifferentialOperators`). Equivalently, they are the properly supported
operators all of whose chart compressions are quantizations of smoothing symbols
(`TauCeti.mem_smoothingPseudodifferentialOperators_iff_isSmoothing`). Their principal symbols
vanish in every order. Having order `-∞` is a local property of a properly supported operator `P`:
it holds as soon as `f P g` has order `-∞` for all compactly supported smooth functions `f` and `g`
(`TauCeti.mem_smoothingPseudodifferentialOperators_of_forall_hasCompactSupport`).

The patching of pseudodifferential operators from local data rests on two facts, as in
Hörmander (III, §18.1) and Melrose (*Introduction to Microlocal Analysis*, §5.3):

* **Pseudolocality.** If `P` is a classical pseudodifferential operator and `f`, `g` are smooth
  functions with disjoint supports, then `f P g` has order `-∞`
  (`TauCeti.mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators`). In a chart, its
  compression only involves the kernel of the chart symbol away from the diagonal, which is
  smooth (`TauCeti.Symbol.exists_isSmoothing_smul_quantizeSchwartzValue_comp_eq`).
* **Localization.** If `φ` and `ψ` are cutoffs in a chart `e` and `a` is the symbol of the chart
  compression of `P` by `φ` and `ψ`, then `φ P ψ`, with the cutoffs read on `M`, is exactly the
  chart quantization of `a`
  (`OpenPartialHomeomorph.chartQuantization_eq_mulLeft_comp_comp_mulLeft`, next to the chart
  quantization itself).

Together they show that a classical pseudodifferential operator is, modulo an operator of order
`-∞`, the sum of the chart quantizations of its chart symbols: for cutoffs `ρᵢ` in charts `eᵢ`
and cutoffs `χᵢ` equal to `1` near the supports of the `ρᵢ`, the operator `(∑ᵢ ρᵢ) P` differs from
`∑ᵢ Op_{eᵢ}(aᵢ)` by an operator of order `-∞`, where `aᵢ` is the symbol of the compression of `P`
by `ρᵢ` and `χᵢ`
(`TauCeti.mulLeft_sum_comp_sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators`).
When the `ρᵢ` add up to `1`, this is `P` itself
(`TauCeti.sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators`). This is the
converse of `OpenPartialHomeomorph.chartQuantization_mem_classicalPseudodifferentialOperators`.
On a σ-compact manifold, the locally finite version with charts and cutoffs chosen once for all
operators is `TauCeti.exists_sub_patchedQuantization_mem_smoothingPseudodifferentialOperators`.

## Main definitions

* `TauCeti.smoothingPseudodifferentialOperators`: the operators of order `-∞` on `M`.

## Main results

* `TauCeti.mem_smoothingPseudodifferentialOperators_iff_isSmoothing`: an operator has order `-∞`
  exactly when it is properly supported and its chart compressions are quantizations of smoothing
  symbols.
* `TauCeti.isSmoothing_of_eq_complexChartCompression`: every chart symbol of an operator of order
  `-∞` is smoothing.
* `OpenPartialHomeomorph.chartQuantization_mem_smoothingPseudodifferentialOperators`: chart
  quantizations of classical symbols whose full symbol is smoothing have order `-∞`.
* `TauCeti.mem_smoothingPseudodifferentialOperators_of_eq_complexChartCompression`: conversely, an
  operator localized in a chart with a smoothing chart symbol has order `-∞`.
* `TauCeti.mem_smoothingPseudodifferentialOperators_iff_forall_mem`: an operator has order `-∞`
  exactly when it has every order `m - N`, `N ∈ ℕ`, for one real `m`.
* `TauCeti.classicalPrincipalSymbol_eq_zero_of_mem_smoothingPseudodifferentialOperators`: the
  principal symbol of an operator of order `-∞` vanishes in every order.
* `TauCeti.mem_smoothingPseudodifferentialOperators_of_forall_hasCompactSupport`: a properly
  supported operator has order `-∞` as soon as all its localizations by compactly supported smooth
  functions do.
* `TauCeti.mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators`: pseudolocality.
* `TauCeti.mem_smoothingPseudodifferentialOperators_of_forall_mulLeft_comp_comp_mulLeft_mem`: order
  `-∞` is local: an operator has order `-∞` when its compressions by cutoffs in the charts of a
  family covering `M` do.
* `TauCeti.sub_sum_chartQuantization_mem_smoothingPseudodifferentialOperators`: a classical
  pseudodifferential operator is a sum of chart quantizations modulo an operator of order `-∞`,
  given cutoffs in charts adding up to `1`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorem 18.1.17
  and Definition 18.1.20.
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3, Proposition 5.1.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

open Set Filter
open scoped ContDiff Manifold Distributions SchwartzMap Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-! ### Operators of order `-∞` -/

/-- The **operators of order `-∞`** on a manifold `M` modelled on `ℝⁿ`: the classical
pseudodifferential operators of every real order. Their chart compressions are the quantizations
of smoothing symbols (`TauCeti.mem_smoothingPseudodifferentialOperators_iff_isSmoothing`). -/
noncomputable def smoothingPseudodifferentialOperators :
    Submodule ℂ (C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :=
  ⨅ m : ℝ, classicalPseudodifferentialOperators m

theorem mem_smoothingPseudodifferentialOperators_iff :
    P ∈ smoothingPseudodifferentialOperators ↔
      ∀ m : ℝ, P ∈ classicalPseudodifferentialOperators m :=
  Submodule.mem_iInf _

/-- An operator of order `-∞` is a classical pseudodifferential operator of every order `m`. -/
theorem smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators (m : ℝ) :
    smoothingPseudodifferentialOperators (n := n) (M := M) ≤
      classicalPseudodifferentialOperators m :=
  iInf_le _ m

/-- **Operators of order `-∞` in charts.** For any real `m`, an operator has order `-∞` exactly
when it is properly supported and, for every chart `e` of the maximal atlas and all cutoffs `φ`,
`ψ`, its chart compression is the quantization of a smoothing symbol of order `m`. -/
theorem mem_smoothingPseudodifferentialOperators_iff_isSmoothing (m : ℝ) :
    P ∈ smoothingPseudodifferentialOperators ↔ IsProperlySupported P ∧
      ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n))
        (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
        (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), ∃ r : Symbol n ℂ ℂ m, r.IsSmoothing ∧
          ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
            quantizeSchwartzValue r.coefficient u x =
              e.complexChartCompression he φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
  refine ⟨fun hP ↦ ⟨(mem_classicalPseudodifferentialOperators_iff.1
      (mem_smoothingPseudodifferentialOperators_iff.1 hP m)).1, fun e he φ ψ ↦ ?_⟩,
    fun ⟨hP, h⟩ ↦ mem_smoothingPseudodifferentialOperators_iff.2 fun m' ↦ ?_⟩
  · -- The chart symbols of order `m` and of order `m'` have the same quantization, hence the
    -- same coefficient.
    obtain ⟨a, ha⟩ := (mem_classicalPseudodifferentialOperators_iff.1
      (mem_smoothingPseudodifferentialOperators_iff.1 hP m)).2 e he φ ψ
    refine ⟨a.toSymbol,
      Symbol.isSmoothing_iff_forall_exists_quantizeSchwartzValue_eq.2 fun m' ↦ ?_, ha⟩
    obtain ⟨b, hb⟩ := (mem_classicalPseudodifferentialOperators_iff.1
      (mem_smoothingPseudodifferentialOperators_iff.1 hP m')).2 e he φ ψ
    exact ⟨b.toSymbol, fun u _ ↦ funext fun x ↦ (hb u x).trans (ha u x).symm⟩
  · refine mem_classicalPseudodifferentialOperators_iff.2 ⟨hP, fun e he φ ψ ↦ ?_⟩
    obtain ⟨r, hr, hop⟩ := h e he φ ψ
    obtain ⟨b, hb⟩ := Symbol.isSmoothing_iff.1 hr m'
    refine ⟨ClassicalSymbol.ofIsSmoothing b (hr.of_coefficient_eq hb), fun u x ↦ ?_⟩
    rw [ClassicalSymbol.toSymbol_ofIsSmoothing, hb, hop]

/-! ### Pseudolocality -/

/-- In a chart `e`, the compression of `f P g` by `φ` and `ψ` vanishes off the set of points of
`tsupport φ` read on `M` inside `tsupport f`, and only sees its input on the set of points of
`tsupport ψ` read on `M` inside `tsupport g`. So the input may be multiplied by a cutoff `ψ₁` equal
to `1` on the second set, and the output by a cutoff `φ₁` equal to `1` on the first. -/
private theorem complexChartCompression_mulLeft_comp_comp_mulLeft_eq_smul
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    {φ₁ ψ₁ : CoordinateSpace n → ℝ} (hφ₁ : EqOn φ₁ 1 (tsupport φ ∩ e.symm ⁻¹' tsupport f))
    (hψ₁ : EqOn ψ₁ 1 (tsupport ψ ∩ e.symm ⁻¹' tsupport g)) {u w : 𝓢(CoordinateSpace n, ℂ)}
    (hw : ∀ y, w y = ψ₁ y • u y) (x : CoordinateSpace n) :
    φ₁ x • e.complexChartCompression he φ ψ
        (LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ g)
        (ContMDiffMap.ofContDiff w (w.smooth ⊤)) x =
      e.complexChartCompression he φ ψ (LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ g)
        (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
  have hinput : g * e.complexCutoffPullback he ψ (ContMDiffMap.ofContDiff w (w.smooth ⊤)) =
      g * e.complexCutoffPullback he ψ (ContMDiffMap.ofContDiff u (u.smooth ⊤)) := by
    ext p
    by_cases hp : p ∈ e.source
    · rw [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
        e.mul_complexCutoffPullback_apply_of_eq_smul he ψ hψ₁
          (fun y ↦ by rw [ContMDiffMap.coe_ofContDiff, hw]) hp,
        e.complexCutoffPullback_apply_of_mem he _ _ hp, ContMDiffMap.coe_ofContDiff]
    · simp [OpenPartialHomeomorph.complexCutoffPullback_apply_of_notMem he _ _ hp]
  simp only [OpenPartialHomeomorph.complexChartCompression_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, hinput, ContMDiffMap.coe_mul, Pi.mul_apply]
  exact smul_eq_right_of_ne_zero_imp_eq_one fun h ↦
    hφ₁ ⟨subset_tsupport _ (left_ne_zero_of_smul h),
      subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_smul h))⟩

/-- **Pseudolocality.** If `P` is a classical pseudodifferential operator and `f`, `g` are smooth
functions with disjoint supports, then `u ↦ f · P (g u)` has order `-∞`. -/
theorem mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators {m : ℝ}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hfg : Disjoint (tsupport f) (tsupport g)) :
    LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ g ∈
      smoothingPseudodifferentialOperators := by
  have hQ := mem_classicalPseudodifferentialOperators_iff.1
    (mulLeft_comp_mem_classicalPseudodifferentialOperators
      (comp_mulLeft_mem_classicalPseudodifferentialOperators hP g) f)
  refine (mem_smoothingPseudodifferentialOperators_iff_isSmoothing m).2
    ⟨hQ.1, fun e he φ ψ ↦ ?_⟩
  obtain ⟨a, ha⟩ := hQ.2 e he φ ψ
  -- In the chart, the output of the compression is supported in the compact set `F` and only
  -- depends on the input on the compact set `G`; these are disjoint since `f` and `g` are. Choose
  -- cutoffs `φ₁ = 1` on `F` and `ψ₁ = 1` on `G` with disjoint supports.
  have hF := φ.hasCompactSupport.isCompact.inter_preimage
    (e.continuousOn_symm.mono φ.tsupport_subset) (isClosed_tsupport f)
  have hG := ψ.hasCompactSupport.isCompact.inter_preimage
    (e.continuousOn_symm.mono ψ.tsupport_subset) (isClosed_tsupport g)
  obtain ⟨U, V, hU, hV, hFU, hGV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact hF hG
    (disjoint_left.2 fun x hxF hxG ↦ hfg.ne_of_mem hxF.2 hxG.2 rfl)
  obtain ⟨φ₁, hφ₁, -, hφ₁1, hφ₁c, hφ₁U⟩ := hF.exists_contDiff_cutoff hU hFU
  obtain ⟨ψ₁, hψ₁, -, hψ₁1, hψ₁c, hψ₁V⟩ := hG.exists_contDiff_cutoff hV hGV
  -- Away from the diagonal the kernel of `Op(a)` is smooth, so `φ₁ Op(a) ψ₁` is smoothing.
  obtain ⟨r, hr, hop⟩ := a.toSymbol.exists_isSmoothing_smul_quantizeSchwartzValue_comp_eq
    (κ := OpenPartialHomeomorph.refl (CoordinateSpace n)) contDiff_id.contDiffOn
    contDiff_id.contDiffOn hφ₁ hφ₁c (subset_univ _) hψ₁ hψ₁c (subset_univ _)
    (hUV.mono hφ₁U hψ₁V)
  refine ⟨r, hr, fun u x ↦ ?_⟩
  -- The compression of `f P g` is `φ₁ Op(a) ψ₁`.
  set w : 𝓢(CoordinateSpace n, ℂ) :=
    (hψ₁c.smul_right (f' := ⇑u)).toSchwartzMap (hψ₁.smul (u.smooth ⊤))
  have hw (y : CoordinateSpace n) : w y = ψ₁ y • u y := HasCompactSupport.toSchwartzMap_toFun _ _ y
  rw [← hop u w (fun y _ ↦ hw y) (fun z hz ↦ (hz (mem_univ z)).elim) x,
    ← complexChartCompression_mulLeft_comp_comp_mulLeft_eq_smul he φ ψ
      (fun y hy ↦ interior_subset (hφ₁1 hy)) (fun y hy ↦ interior_subset (hψ₁1 hy)) hw x, ← ha]
  simp

/-! ### Order `-∞` is a local property -/

end TauCeti

/-! ### Chart quantizations modulo operators of order `-∞` -/

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {m : ℝ}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {ι : Type*} {s : Finset ι} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ρ χ φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {a : ι → ClassicalSymbol n ℂ ℂ m}

end TauCeti
