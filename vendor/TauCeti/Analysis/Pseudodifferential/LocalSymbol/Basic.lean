/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Pseudodifferential/LocalSymbol/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Pseudodifferential.Symbol.Smoothing
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.CoordinateDeriv.Locality

/-!
# Symbols on an open set of positions

For an open set `U ⊆ ℝⁿ`, a symbol of order `m` on `U × ℝⁿ` is a map `a(x, ξ)`, smooth on
`U × ℝⁿ`, such that on every compact set `K ⊆ U` of positions every mixed derivative satisfies

`‖∂_x^α ∂_ξ^β a(x, ξ)‖ ≤ C_{K,α,β} ⟨ξ⟩^(m - |β|)` for `x ∈ K` and all `ξ`.

These are the symbols that arise in a chart of a manifold, whose domain is an open subset of `ℝⁿ`.
We define their class `TauCeti.LocalSymbol U V W m` and show that it is a complex vector space. As
for homogeneous symbols at `ξ = 0`, values outside the domain are fixed by a convention: the
coefficient is `0` at every position outside `U`. So a local symbol is determined by its values on
`U × ℝⁿ` (`TauCeti.LocalSymbol.ext_of_mem`), and its mixed derivatives at positions of `U` are the
usual ones, since they only depend on the values nearby (`TauCeti.mixedDeriv_congr_of_eventually`).

The local classes are compared with the class `TauCeti.Symbol n V W m` of symbols on `ℝⁿ × ℝⁿ`:

* `TauCeti.Symbol.restrict`: a symbol on `ℝⁿ × ℝⁿ` restricts to a symbol on `U × ℝⁿ` with the same
  estimates on the compact subsets of `U`;
* `TauCeti.LocalSymbol.restrict`: a symbol on `U × ℝⁿ` restricts to every smaller open set, and
  restrictions compose (`TauCeti.LocalSymbol.restrict_restrict`,
  `TauCeti.Symbol.restrict_restrict`);
* `TauCeti.Symbol.restrictTopEquiv`: for `U = ℝⁿ` restriction is a linear equivalence
  (`TauCeti.Symbol.restrict_top`), so the local class over all of `ℝⁿ` is exactly
  `TauCeti.Symbol`.

A smooth coefficient on `U × ℝⁿ` need not extend smoothly to `ℝⁿ × ℝⁿ` (for instance `1 / x₁` on
the half-space `x₁ > 0`), so for `U ≠ ℝⁿ` a local symbol is in general not the restriction of a
global one. It does extend after multiplication by a cutoff:

* `TauCeti.LocalSymbol.extend`: after multiplication by a smooth cutoff `ψ(x)` whose support is a
  closed subset of `ℝⁿ` contained in `U`, a symbol on `U` extends by zero to a symbol on `ℝⁿ`.
  For a compactly supported cutoff the extension has compact spatial support
  (`TauCeti.LocalSymbol.hasCompactSpatialSupport_extend`), so it satisfies its estimates uniformly
  in the position (`TauCeti.Symbol.HasCompactSpatialSupport.isUniform`). Restricting the extension
  to an open set on which `ψ = 1` recovers the restriction of the original symbol
  (`TauCeti.LocalSymbol.restrict_extend_of_eqOn_one`). The extension only depends on the cutoff
  on `U` (`TauCeti.LocalSymbol.extend_congr`). The mixed derivatives of the extension obey
  the Leibniz bound `TauCeti.LocalSymbol.norm_mixedDeriv_cutoff_smul_le` in terms of those of the
  original symbol, vanish outside `tsupport ψ`
  (`TauCeti.mixedDeriv_comp_fst_smul_eq_zero_of_notMem_tsupport`), and are those of the original
  symbol near positions where `ψ = 1` (`TauCeti.LocalSymbol.mixedDeriv_extend_of_eventuallyEq_one`).

The order inclusions `TauCeti.LocalSymbol.inclusion` commute with restriction and extension.
The smoothing symbols on `U` (`TauCeti.LocalSymbol.IsSmoothing`), of every real order on `U`, are
preserved by restriction and by the cut-off extension, and the restriction of a smoothing symbol
on `ℝⁿ` is smoothing on `U`. Over `U = ℝⁿ` they are the smoothing symbols on `ℝⁿ`
(`TauCeti.Symbol.isSmoothing_restrictTopEquiv_iff`).

Conversely, `TauCeti.LocalSymbol.ofEventuallyEq` builds a local symbol from a function that agrees,
near every position in `U`, with a symbol on `ℝⁿ`: the estimates of a local symbol only involve
the coefficient near positions of `U`. Every local symbol is of this form: near each position of
`U` it agrees with its extension by a cutoff equal to `1` near that position
(`TauCeti.LocalSymbol.exists_symbol_eventually_eq`). Two local symbols agreeing near every
position of `U` with a common symbol on `ℝⁿ` are equal
(`TauCeti.LocalSymbol.ext_of_symbol_eventually_eq`), and such representatives are compatible with
sums and scalar multiples (`TauCeti.LocalSymbol.eventually_coefficient_add_eq`,
`TauCeti.LocalSymbol.eventually_coefficient_smul_eq`); this transfers identities between symbols
on `ℝⁿ` to local symbols. Over all of `ℝⁿ`, `TauCeti.Symbol.ofEventuallyEq` glues a symbol on
`ℝⁿ × ℝⁿ` in the same way.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (1.15).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Definition 18.1.1.
-/

public section

noncomputable section

open scoped ContDiff Topology
open Set Filter

namespace TauCeti

variable {n : ℕ}

/-- The class `S^m_{1,0}` of symbols of order `m` on `U × ℝⁿ`, for an open set `U ⊆ ℝⁿ` of
positions, with values in `V →L[ℂ] W`: maps `a`, smooth on `U × ℝⁿ`, such that on every compact
set `K ⊆ U` of positions and for all words `α`, `β` of coordinate indices,
`‖∂_x^α ∂_ξ^β a(x, ξ)‖ ≤ C ⟨ξ⟩^(m - |β|)` for some `C`, all `x ∈ K` and all frequencies `ξ`. By
convention the coefficient vanishes at positions outside `U`. -/
@[ext]
structure LocalSymbol (U : TopologicalSpace.Opens (CoordinateSpace n)) (V W : Type*)
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] (m : ℝ) where
  /-- The coefficient `a(x, ξ)` of the symbol at the position `x` and the frequency `ξ`, set to
  `0` at positions outside `U`. -/
  coefficient : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W
  contDiffOn_coefficient : ContDiffOn ℝ ∞ coefficient ((U : Set (CoordinateSpace n)) ×ˢ univ)
  coefficient_of_notMem : ∀ x ∉ U, ∀ ξ, coefficient (x, ξ) = 0
  exists_bound : ∀ K : Set (CoordinateSpace n), K ⊆ U → IsCompact K → ∀ α β : List (Fin n),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)

namespace LocalSymbol

variable {U U' U'' : TopologicalSpace.Opens (CoordinateSpace n)} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}

theorem coefficient_injective : Function.Injective
    (coefficient : LocalSymbol U V W m → CoordinateSpace n × CoordinateSpace n → _) :=
  fun _ _ h => LocalSymbol.ext h

/-- A local symbol is determined by its values at the positions of its domain. -/
theorem ext_of_mem {a b : LocalSymbol U V W m}
    (h : ∀ x ∈ U, ∀ ξ, a.coefficient (x, ξ) = b.coefficient (x, ξ)) : a = b := by
  ext1
  funext ⟨x, ξ⟩
  by_cases hx : x ∈ U
  · exact h x hx ξ
  · rw [a.coefficient_of_notMem x hx ξ, b.coefficient_of_notMem x hx ξ]

/-- At a position `x ∈ U`, the coefficient of a local symbol agrees nearby with a smooth function on
all of `ℝⁿ × ℝⁿ`. -/
private theorem exists_contDiff_eventually_eq_coefficient (a : LocalSymbol U V W m)
    {x : CoordinateSpace n} (hx : x ∈ U) :
    ∃ g : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W, ContDiff ℝ ∞ g ∧
      ∀ᶠ y in 𝓝 x, ∀ η, g (y, η) = a.coefficient (y, η) :=
  let ⟨g, hg, hga, _⟩ := a.contDiffOn_coefficient.exists_contDiff_eventually_eq_prod_univ
    isCompact_singleton U.isOpen (singleton_subset_iff.2 hx)
  ⟨g, hg, hga x rfl⟩

section Module

instance : Zero (LocalSymbol U V W m) where
  zero :=
    { coefficient := 0
      contDiffOn_coefficient := contDiffOn_const
      coefficient_of_notMem := fun _ _ _ => rfl
      exists_bound := fun _ _ _ α β => ⟨0, le_rfl, fun x _ ξ => by simp [mixedDeriv_zero]⟩ }

instance : Add (LocalSymbol U V W m) where
  add a b :=
    { coefficient := a.coefficient + b.coefficient
      contDiffOn_coefficient := a.contDiffOn_coefficient.add b.contDiffOn_coefficient
      coefficient_of_notMem := fun x hx ξ => by
        simp [a.coefficient_of_notMem x hx ξ, b.coefficient_of_notMem x hx ξ]
      exists_bound := fun K hKU hK α β => by
        obtain ⟨C, hC, ha⟩ := a.exists_bound K hKU hK α β
        obtain ⟨D, hD, hb⟩ := b.exists_bound K hKU hK α β
        refine ⟨C + D, add_nonneg hC hD, fun x hx ξ => ?_⟩
        obtain ⟨f, hf, hfa⟩ := a.exists_contDiff_eventually_eq_coefficient (hKU hx)
        obtain ⟨g, hg, hgb⟩ := b.exists_contDiff_eventually_eq_coefficient (hKU hx)
        have hfg : ∀ᶠ y in 𝓝 x, ∀ η, (a.coefficient + b.coefficient) (y, η) = (f + g) (y, η) := by
          filter_upwards [hfa, hgb] with y hya hyb η
          rw [Pi.add_apply, Pi.add_apply, hya, hyb]
        rw [mixedDeriv_congr_of_eventually hfg]
        refine norm_mixedDeriv_add_le hf hg ?_ ?_
        · rw [mixedDeriv_congr_of_eventually hfa]
          exact ha x hx ξ
        · rw [mixedDeriv_congr_of_eventually hgb]
          exact hb x hx ξ }

instance : SMul ℂ (LocalSymbol U V W m) where
  smul c a :=
    { coefficient := c • a.coefficient
      contDiffOn_coefficient := a.contDiffOn_coefficient.const_smul c
      coefficient_of_notMem := fun x hx ξ => by simp [a.coefficient_of_notMem x hx ξ]
      exists_bound := fun K hKU hK α β => by
        obtain ⟨C, hC, ha⟩ := a.exists_bound K hKU hK α β
        refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun x hx ξ => ?_⟩
        obtain ⟨f, _, hfa⟩ := a.exists_contDiff_eventually_eq_coefficient (hKU hx)
        have hcf : ∀ᶠ y in 𝓝 x, ∀ η, (c • a.coefficient) (y, η) = (c • f) (y, η) := by
          filter_upwards [hfa] with y hy η
          rw [Pi.smul_apply, Pi.smul_apply, hy]
        rw [mixedDeriv_congr_of_eventually hcf]
        refine norm_mixedDeriv_smul_le c ?_
        rw [mixedDeriv_congr_of_eventually hfa]
        exact ha x hx ξ }

instance : Neg (LocalSymbol U V W m) where
  neg a := (-1 : ℂ) • a

instance : Sub (LocalSymbol U V W m) where
  sub a b := a + -b

instance : SMul ℕ (LocalSymbol U V W m) where
  smul k a := (k : ℂ) • a

instance : SMul ℤ (LocalSymbol U V W m) where
  smul k a := (k : ℂ) • a

@[simp]
theorem coefficient_zero : (0 : LocalSymbol U V W m).coefficient = 0 := (rfl)

@[simp]
theorem coefficient_add (a b : LocalSymbol U V W m) :
    (a + b).coefficient = a.coefficient + b.coefficient := (rfl)

@[simp]
theorem coefficient_smul (c : ℂ) (a : LocalSymbol U V W m) :
    (c • a).coefficient = c • a.coefficient := (rfl)

@[simp]
theorem coefficient_neg (a : LocalSymbol U V W m) : (-a).coefficient = -a.coefficient :=
  neg_one_smul ℂ a.coefficient

@[simp]
theorem coefficient_sub (a b : LocalSymbol U V W m) :
    (a - b).coefficient = a.coefficient - b.coefficient := by
  rw [sub_eq_add_neg a.coefficient]
  exact congrArg (a.coefficient + ·) (coefficient_neg b)

@[simp]
theorem coefficient_nsmul (k : ℕ) (a : LocalSymbol U V W m) :
    (k • a).coefficient = k • a.coefficient :=
  Nat.cast_smul_eq_nsmul ℂ k a.coefficient

@[simp]
theorem coefficient_zsmul (k : ℤ) (a : LocalSymbol U V W m) :
    (k • a).coefficient = k • a.coefficient :=
  Int.cast_smul_eq_zsmul ℂ k a.coefficient

instance : AddCommGroup (LocalSymbol U V W m) :=
  coefficient_injective.addCommGroup _ coefficient_zero coefficient_add coefficient_neg
    coefficient_sub (fun a k => coefficient_nsmul k a) (fun a k => coefficient_zsmul k a)

instance : Module ℂ (LocalSymbol U V W m) :=
  coefficient_injective.module ℂ ⟨⟨coefficient, coefficient_zero⟩, coefficient_add⟩
    coefficient_smul

end Module

section OfEventuallyEq

/-- A function on `ℝⁿ × ℝⁿ` that vanishes at positions outside `U` is a symbol of order `m` on
`U` as soon as, near every position in `U`, it agrees with a symbol of order `m` on `ℝⁿ`. This is
how local symbols are built from global ones, for instance after multiplication by a cutoff that
equals `1` near a position. -/
def ofEventuallyEq (f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (hf : ∀ x ∉ U, ∀ ξ, f (x, ξ) = 0)
    (h : ∀ x ∈ U, ∃ s : Symbol n V W m, ∀ᶠ y in 𝓝 x, ∀ η, s.coefficient (y, η) = f (y, η)) :
    LocalSymbol U V W m where
  coefficient := f
  contDiffOn_coefficient := by
    rintro ⟨x, ξ⟩ ⟨hx, -⟩
    obtain ⟨s, hs⟩ := h x hx
    have hsf : s.coefficient =ᶠ[𝓝 (x, ξ)] f :=
      (continuous_fst.tendsto (x, ξ)).eventually hs |>.mono fun p hp => hp p.2
    exact (s.contDiff_coefficient.contDiffAt.congr_of_eventuallyEq hsf.symm).contDiffWithinAt
  coefficient_of_notMem := hf
  exists_bound K hKU hK α β := by
    choose! s hs using h
    obtain ⟨t, -, hKt⟩ := hK.elim_nhds_subcover
      (fun x => interior {y | ∀ η, (s x).coefficient (y, η) = f (y, η)})
      fun x hx => interior_mem_nhds.2 (hs x (hKU hx))
    choose C hC hsC using fun x => (s x).exists_bound K hK α β
    refine ⟨∑ x ∈ t, C x, Finset.sum_nonneg fun x _ => hC x, fun y hy ξ => ?_⟩
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hKt hy)
    rw [← mixedDeriv_congr_of_eventually (mem_interior_iff_mem_nhds.1 hyx)]
    exact (hsC x y hy ξ).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun x _ => hC x) hxt) (by positivity))

@[simp]
theorem coefficient_ofEventuallyEq (f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (hf : ∀ x ∉ U, ∀ ξ, f (x, ξ) = 0)
    (h : ∀ x ∈ U, ∃ s : Symbol n V W m, ∀ᶠ y in 𝓝 x, ∀ η, s.coefficient (y, η) = f (y, η)) :
    (ofEventuallyEq f hf h).coefficient = f :=
  (rfl)

end OfEventuallyEq

section Restrict

/-- The restriction of a local symbol on `U` to a smaller open set `U'`, extended by zero at
positions outside `U'`. It satisfies the same estimates on the compact subsets of `U'`. -/
def restrict (h : U' ≤ U) : LocalSymbol U V W m →ₗ[ℂ] LocalSymbol U' V W m where
  toFun a :=
    { coefficient := ((U' : Set (CoordinateSpace n)) ×ˢ univ).indicator a.coefficient
      contDiffOn_coefficient := (a.contDiffOn_coefficient.mono (prod_mono h subset_rfl)).congr
        fun _ hp => indicator_of_mem hp _
      coefficient_of_notMem := fun x hx ξ => indicator_of_notMem (by simp [hx]) _
      exists_bound := fun K hKU' hK α β => by
        obtain ⟨C, hC, ha⟩ := a.exists_bound K (hKU'.trans h) hK α β
        refine ⟨C, hC, fun x hx ξ => ?_⟩
        rw [mixedDeriv_indicator_of_mem_nhds
          (prod_mem_nhds (U'.isOpen.mem_nhds (hKU' hx)) Filter.univ_mem)]
        exact ha x hx ξ }
  map_add' a b := by
    ext1
    exact indicator_add' _ _ _
  map_smul' c a := by
    ext1
    exact indicator_const_smul _ c _

@[simp]
theorem coefficient_restrict_of_mem (h : U' ≤ U) (a : LocalSymbol U V W m)
    {x : CoordinateSpace n} (hx : x ∈ U') (ξ : CoordinateSpace n) :
    (restrict h a).coefficient (x, ξ) = a.coefficient (x, ξ) :=
  indicator_of_mem (mk_mem_prod hx (mem_univ ξ)) _

@[simp]
theorem coefficient_restrict_of_notMem (h : U' ≤ U) (a : LocalSymbol U V W m)
    {x : CoordinateSpace n} (hx : x ∉ U') (ξ : CoordinateSpace n) :
    (restrict h a).coefficient (x, ξ) = 0 :=
  (restrict h a).coefficient_of_notMem x hx ξ

end Restrict

section Inclusion

variable {m' : ℝ}

end Inclusion

end LocalSymbol

namespace Symbol

variable {U U' : TopologicalSpace.Opens (CoordinateSpace n)} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {m : ℝ}

/-- Over all of `ℝⁿ`, the local symbols are exactly the symbols on `ℝⁿ × ℝⁿ`: a symbol on
`ℝⁿ × ℝⁿ` is a local symbol on `⊤` with the same coefficient, and this is a linear equivalence. -/
def restrictTopEquiv :
    Symbol n V W m ≃ₗ[ℂ] LocalSymbol (⊤ : TopologicalSpace.Opens (CoordinateSpace n)) V W m where
  toFun a :=
    { coefficient := a.coefficient
      contDiffOn_coefficient := a.contDiff_coefficient.contDiffOn
      coefficient_of_notMem := fun x hx => absurd (TopologicalSpace.Opens.mem_top x) hx
      exists_bound := fun K _ hK α β => a.exists_bound K hK α β }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a :=
    { coefficient := a.coefficient
      contDiff_coefficient := contDiffOn_univ.1 <| by
        simpa using a.contDiffOn_coefficient
      exists_bound := fun K hK α β => a.exists_bound K (by simp) hK α β }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coefficient_restrictTopEquiv_apply (a : Symbol n V W m) :
    (restrictTopEquiv a).coefficient = a.coefficient := (rfl)

@[simp]
theorem coefficient_restrictTopEquiv_symm_apply
    (a : LocalSymbol (⊤ : TopologicalSpace.Opens (CoordinateSpace n)) V W m) :
    (restrictTopEquiv.symm a : Symbol n V W m).coefficient = a.coefficient := (rfl)

/-- The restriction of a symbol on `ℝⁿ × ℝⁿ` to the open set `U` of positions, extended by zero
at positions outside `U`: the restriction from `⊤` to `U` of the corresponding local symbol. It
satisfies the same estimates on the compact subsets of `U`. -/
def restrict (U : TopologicalSpace.Opens (CoordinateSpace n)) :
    Symbol n V W m →ₗ[ℂ] LocalSymbol U V W m :=
  LocalSymbol.restrict le_top ∘ₗ restrictTopEquiv.toLinearMap

@[simp]
theorem coefficient_restrict_of_mem (a : Symbol n V W m) {x : CoordinateSpace n} (hx : x ∈ U)
    (ξ : CoordinateSpace n) : (a.restrict U).coefficient (x, ξ) = a.coefficient (x, ξ) :=
  LocalSymbol.coefficient_restrict_of_mem le_top (restrictTopEquiv a) hx ξ

/-- Restricting the local symbol on `⊤` corresponding to a symbol on `ℝⁿ` gives the restriction of
that symbol. -/
@[simp]
theorem restrict_restrictTopEquiv (h : U ≤ ⊤) (a : Symbol n V W m) :
    LocalSymbol.restrict h (restrictTopEquiv a) = a.restrict U :=
  (rfl)

end Symbol

namespace LocalSymbol

variable {U U' : TopologicalSpace.Opens (CoordinateSpace n)} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {m m' : ℝ}

section Extend

variable {ψ : CoordinateSpace n → ℝ}

/-- The cut-off coefficient `ψ(x) a(x, ξ)`, for a smooth cutoff `ψ` whose support is a closed
subset of `ℝⁿ` contained in `U`, is smooth on all of `ℝⁿ × ℝⁿ`. -/
private theorem contDiff_cutoff_smul (a : LocalSymbol U V W m) (hψ : ContDiff ℝ ∞ ψ)
    (hψU : tsupport ψ ⊆ U) : ContDiff ℝ ∞ fun p => ψ p.1 • a.coefficient p := by
  refine a.contDiffOn_coefficient.contDiff_smul_of_tsupport_subset (U.isOpen.prod isOpen_univ)
    (hψ.comp contDiff_fst).contDiffOn ?_
  refine (tsupport_comp_subset_preimage ψ continuous_fst).trans ?_
  rw [← prod_univ]
  exact prod_mono hψU subset_rfl

/-- **Leibniz bound for the cut-off coefficient.** At a position `x ∈ U`, the mixed derivative
`∂_x^α ∂_ξ^β` of `ψ(x) a(x, ξ)` is at most
`∑ᵢ (|α| choose i) ‖D^i ψ(x)‖ ∑_{|w| = |α| - i} ‖∂_x^w ∂_ξ^β a(x, ξ)‖`. -/
theorem norm_mixedDeriv_cutoff_smul_le (a : LocalSymbol U V W m) (hψ : ContDiff ℝ ∞ ψ)
    {x : CoordinateSpace n} (hx : x ∈ U) (α β : List (Fin n)) (ξ : CoordinateSpace n) :
    ‖mixedDeriv α β (fun p => ψ p.1 • a.coefficient p) x ξ‖ ≤
      ∑ i ∈ Finset.range (α.length + 1), (α.length.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ x‖ *
        ∑ w : Fin (α.length - i) → Fin n, ‖mixedDeriv (List.ofFn w) β a.coefficient x ξ‖ := by
  -- Near `x`, replace `a` by a smooth function `b` on all of `ℝⁿ × ℝⁿ`.
  obtain ⟨b, hb, hab, -⟩ := a.contDiffOn_coefficient.exists_contDiff_eventually_eq_prod_univ
    isCompact_singleton U.isOpen (singleton_subset_iff.2 hx)
  have hab := hab x rfl
  have hψb : mixedDeriv α β (fun p => ψ p.1 • a.coefficient p) x ξ =
      coordinateDeriv α (fun y => ψ y • coordinateDeriv β (fun η => b (y, η)) ξ) x := by
    rw [mixedDeriv_congr_of_eventually (b := fun p => ψ p.1 • b p)
      (by filter_upwards [hab] with y hy η using by rw [hy]), mixedDeriv_def]
    congr 1
    funext y
    exact congrFun (coordinateDeriv_const_smul β (fun η => b (y, η)) (ψ y)) ξ
  rw [hψb]
  refine (norm_coordinateDeriv_smul_le α (contDiff_infty.1 hψ _)
    (contDiff_infty.1 (contDiff_coordinateDeriv_slice hb β ξ) _) x).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← mixedDeriv_def, mixedDeriv_congr_of_eventually hab]

/-- The cut-off coefficient `ψ(x) a(x, ξ)` satisfies the symbol estimates on every compact set of
positions. -/
private theorem exists_bound_extend (a : LocalSymbol U V W m) (hψ : ContDiff ℝ ∞ ψ)
    (hψU : tsupport ψ ⊆ U) {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ, ‖mixedDeriv α β (fun p => ψ p.1 • a.coefficient p) x ξ‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  -- Bounds for the derivatives of `ψ` and the mixed derivatives of `a` on the compact set
  -- `L = K ∩ tsupport ψ ⊆ U`, outside of which the cut-off coefficient vanishes near `K`.
  set L := K ∩ tsupport ψ
  have hL : IsCompact L := hK.inter_right (isClosed_tsupport ψ)
  have hLU : L ⊆ U := inter_subset_right.trans hψU
  choose B hB using fun i : ℕ => hL.exists_bound_of_continuousOn
    (hψ.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top) (m := i)).continuousOn
  choose C hC0 hC using fun γ : List (Fin n) => a.exists_bound L hLU hL γ β
  have hC' : 0 ≤ ∑ i ∈ Finset.range (α.length + 1), (α.length.choose i : ℝ) * max (B i) 0 *
      ∑ w : Fin (α.length - i) → Fin n, C (List.ofFn w) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => hC0 _)
  refine ⟨_, hC', fun x hx ξ => ?_⟩
  by_cases hxψ : x ∈ tsupport ψ
  · have hxL : x ∈ L := ⟨hx, hxψ⟩
    refine (a.norm_mixedDeriv_cutoff_smul_le hψ (hLU hxL) α β ξ).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hψi : ‖iteratedFDeriv ℝ i ψ x‖ ≤ max (B i) 0 := (hB i x hxL).trans (le_max_left _ _)
    have hai : ∑ w : Fin (α.length - i) → Fin n, ‖mixedDeriv (List.ofFn w) β a.coefficient x ξ‖ ≤
        ∑ w : Fin (α.length - i) → Fin n,
          C (List.ofFn w) * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) :=
      Finset.sum_le_sum fun w _ => hC _ x hxL ξ
    calc _ ≤ (α.length.choose i : ℝ) * max (B i) 0 * ∑ w : Fin (α.length - i) → Fin n,
          C (List.ofFn w) * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by gcongr
      _ = _ := by simp only [Finset.sum_mul, mul_assoc]
  · rw [mixedDeriv_comp_fst_smul_eq_zero_of_notMem_tsupport (a := a.coefficient) hxψ, norm_zero]
    exact mul_nonneg hC' (Real.rpow_pos_of_pos (by positivity) _).le

/-- The extension by zero of the cut-off symbol `ψ(x) a(x, ξ)`, for a smooth cutoff `ψ` whose
support is a closed subset of `ℝⁿ` contained in `U`: a symbol on `ℝⁿ`. -/
def extend (ψ : CoordinateSpace n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψU : tsupport ψ ⊆ U) :
    LocalSymbol U V W m →ₗ[ℂ] Symbol n V W m where
  toFun a :=
    { coefficient := fun p => ψ p.1 • a.coefficient p
      contDiff_coefficient := a.contDiff_cutoff_smul hψ hψU
      exists_bound := fun _ hK α β => a.exists_bound_extend hψ hψU hK α β }
  map_add' a b := by
    ext1
    funext p
    simp [smul_add]
  map_smul' c a := by
    ext1
    funext p
    simp [smul_comm (ψ p.1) c]

variable (hψ : ContDiff ℝ ∞ ψ) (hψU : tsupport ψ ⊆ U)

@[simp]
theorem coefficient_extend (a : LocalSymbol U V W m) (p : CoordinateSpace n × CoordinateSpace n) :
    (extend ψ hψ hψU a).coefficient p = ψ p.1 • a.coefficient p := (rfl)

end Extend

section Representatives

end Representatives

section Smoothing

end Smoothing

end LocalSymbol

end TauCeti
