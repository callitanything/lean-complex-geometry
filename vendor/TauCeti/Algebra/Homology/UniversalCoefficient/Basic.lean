/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Homology/UniversalCoefficient/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Algebra.Homology.Boundaries
public import TauCeti.Algebra.Homology.HomologicalComplex.Projective.Dimension
public import TauCeti.Algebra.Homology.Kronecker
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Algebra.Homology.Ext.Basic

/-!
# The universal coefficient sequence for cohomology

Let `X` be a chain complex in a `k`-linear abelian category `C`, with `k` commutative, and let
`Y : C`. In degree `i = j + 1`, write `Zⱼ` for the cycles of `X`, `Bⱼ = ker(Zⱼ ⟶ Hⱼ(X))` for the
boundaries, and `Hⁱ(Hom(X, Y))` for the cohomology of the cochain complex
`ChainComplex.linearYonedaObj`. This file proves that

`0 ⟶ Ext¹(Hⱼ(X), Y) ⟶ Hⁱ(Hom(X, Y)) ⟶ (Hᵢ(X) ⟶ Y) ⟶ 0`

is exact and split when the inclusions of the cycles `Zᵢ ⟶ Xᵢ` and `Zⱼ ⟶ Xⱼ` are split
monomorphisms and `Zⱼ` is projective. The second map is the Kronecker map
`TauCeti.ChainComplex.kronecker`, which `TauCeti.ChainComplex.kroneckerSection` splits (in
`TauCeti.Algebra.Homology.Kronecker`). This is the universal coefficient theorem for cohomology.
Over a hereditary ring, such as a principal ideal domain, these hypotheses hold for a degreewise
projective complex: the cycles and the boundaries are submodules of projective modules, hence
projective, and a surjection onto the projective boundaries splits. These hypotheses are found by
instance search when every object has projective dimension at most one
(`HomologicalComplex.projective_cycles_of_hasProjectiveDimensionLE_one` and
`HomologicalComplex.projective_cokernel_iCycles_of_hasProjectiveDimensionLE_one`). Over a principal
ideal domain the freeness instances in `TauCeti.Algebra.Homology.PrincipalIdealRing` also suffice.

The first map is built from the extension class of `0 ⟶ Bⱼ ⟶ Zⱼ ⟶ Hⱼ(X) ⟶ 0`. A morphism
`β : Bⱼ ⟶ Y` gives the cocycle `Xᵢ ⟶ Bⱼ ⟶ Y` of `Hom(X, Y)`, through the corestriction of the
differential `Xᵢ ⟶ Xⱼ` to the boundaries. Its class depends only on the image of `β` in
`Ext¹(Hⱼ(X), Y)`, and every element of `Ext¹(Hⱼ(X), Y)` is such an image: the map factors through
the identification `TauCeti.homCokernelEquivExt` of `Ext¹(Hⱼ(X), Y)` with `Hom(Bⱼ, Y)` modulo the
morphisms extending to `Zⱼ`.

When `Hⱼ(X)` is projective and `Zⱼ ⟶ Xⱼ`, `Zᵢ ⟶ Xᵢ` split, the boundary sequence
`0 ⟶ Bⱼ ⟶ Zⱼ ⟶ Hⱼ(X) ⟶ 0` splits directly over any ring `k`, so the Kronecker map in degree
`i = j + 1` is bijective
(`TauCeti.ChainComplex.kronecker_bijective_of_projective_homology_of_add_one_eq`).
For a chain complex indexed by `ℕ` whose terms and homology objects are projective, the
hypotheses hold in every degree over any ring
(`ChainComplex.isSplitMono_iCycles_of_projective_homology`), so the Kronecker map is bijective. In
degree `n` this only needs the homology below `n` to be projective, for instance zero
(`TauCeti.ChainComplex.kronecker_bijective_of_projective_homology_lt`).
When every object has projective dimension at most one, the Kronecker map in degree `n + 1` is
bijective as soon as the single homology object `Hₙ(X)` is projective
(`TauCeti.ChainComplex.kronecker_bijective_succ_of_projective_homology`), whatever the homology
below `n`. So `Hⁿ⁺¹(Hom(X, Y))` vanishes when moreover `Hₙ₊₁(X)` does: a free top homology group
and vanishing homology above it make cohomology vanish above that degree.

## Main declarations

* `TauCeti.ChainComplex.extToHomology`: the map `Ext¹(Hⱼ(X), Y) →ₗ[k] Hⁱ(Hom(X, Y))`,
  characterized by `TauCeti.ChainComplex.extToHomology_extClass_comp_mk₀`.
* `TauCeti.ChainComplex.extToHomology_injective` and
  `TauCeti.ChainComplex.exact_extToHomology_kronecker`: exactness at the first two places.
* `TauCeti.ChainComplex.universalCoefficientEquiv`: the resulting splitting
  `Hⁱ(Hom(X, Y)) ≃ₗ[k] Ext¹(Hⱼ(X), Y) × (Hᵢ(X) ⟶ Y)`, built from
  `TauCeti.ChainComplex.kroneckerSection`.
* `TauCeti.ChainComplex.smul_eq_zero_of_kronecker_eq_zero`: if `r • 𝟙` on `Hⱼ(X)` factors through
  a projective object, `r` annihilates the kernel of the Kronecker map in degree `j + 1`.
* `TauCeti.ChainComplex.kronecker_bijective_of_projective_homology_of_add_one_eq`,
  `TauCeti.ChainComplex.kroneckerEquivOfProjectiveHomologyOfAddOneEq` and
  `TauCeti.ChainComplex.isZero_homology_linearYonedaObj_of_projective_homology_of_add_one_eq`: the
  Kronecker map is bijective in degree `j + 1` over any ring `k` when `Hⱼ(X)` is projective and the
  cycles in degrees `j` and `j + 1` split off, so cohomology vanishes there when `Hⱼ₊₁(X)` does.
* `TauCeti.ChainComplex.kronecker_bijective_of_projective_homology_lt`: the Kronecker map is
  bijective in degree `n` for a complex indexed by `ℕ` with projective terms whose homology is
  projective below `n`, and `TauCeti.ChainComplex.kronecker_bijective_of_projective_homology` in
  every degree when all of its homology is projective.
* `TauCeti.ChainComplex.kronecker_bijective_succ_of_projective_homology` and
  `TauCeti.ChainComplex.isZero_homology_linearYonedaObj_succ_of_projective_homology`: over a
  category whose objects have projective dimension at most one, a projective `Hₙ(X)` makes the
  Kronecker map bijective in degree `n + 1`, and cohomology vanishes there when `Hₙ₊₁(X)` vanishes.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1, Theorem 3.2.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Theorem 3.6.5.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Abelian

universe w

namespace TauCeti.ChainComplex

variable {C : Type*} [Category* C] [Abelian C] {α : Type*} [AddRightCancelSemigroup α] [One α]

section Boundaries

variable {k : Type*} [Ring k] [Linear k C] {X : ChainComplex C α} {Y : C}

variable (k Y) in
/-- The map `Hom(Bⱼ, Y) →ₗ[k] Hⁱ(Hom(X, Y))` sending `β` to the class of the cocycle
`Xᵢ ⟶ Bⱼ ⟶ Y`. -/
private abbrev boundariesHom (i j : α) :
    (kernel (X.homologyπ j) ⟶ Y) →ₗ[k] (X.linearYonedaObj k Y).homology i :=
  homologyClassOfComp k Y (X.toBoundaries i j) (X.d_toBoundaries _ i j)

/-- `TauCeti.kernelSequence_shortExact` for `0 ⟶ Bⱼ ⟶ Zⱼ ⟶ Hⱼ(X) ⟶ 0`, with the terms of the
sequence unfolded, so that its extension class has source `Hⱼ(X)` and target `Bⱼ` up to
reducible defeq. -/
private lemma boundaries_shortExact (j : α) :
    (ShortComplex.mk (kernel.ι (X.homologyπ j)) (X.homologyπ j) (kernel.condition _)).ShortExact :=
  kernelSequence_shortExact (X.homologyπ j)

/-- A morphism `Bⱼ ⟶ Y` extending to the cycles `Zⱼ` gives a coboundary, when the inclusion of
the cycles `Zⱼ ⟶ Xⱼ` is split: it extends to `Xⱼ`. -/
private lemma range_leftComp_le_ker (i j : α) [IsSplitMono (X.iCycles j)] :
    LinearMap.range (Linear.leftComp k Y (kernel.ι (X.homologyπ j))) ≤
      LinearMap.ker (boundariesHom k Y (X := X) i j) := by
  rintro _ ⟨γ, rfl⟩
  -- `Xᵢ ⟶ Bⱼ ⟶ Zⱼ ⟶ Y` is the coboundary of `Xⱼ ⟶ Zⱼ ⟶ Y`, using the retraction of `Zⱼ ⟶ Xⱼ`
  rw [LinearMap.mem_ker, homologyClassOfComp_eq _ _ _
    ((X.linearYonedaObj k Y).toCycles j i (retraction (X.iCycles j) ≫ γ))
    ((linearYonedaObj_iCycles_toCycles_apply j i _).trans (by
      rw [Linear.leftComp_apply, X.toBoundaries_ι_assoc, ← X.toCycles_i_assoc,
        IsSplitMono.id_assoc]))]
  exact linearYonedaObj_homologyπ_toCycles_apply j i _

/-- In degree `i = j + 1`, a cohomology class of `Hom(X, Y)` evaluates to zero on homology
precisely when it comes from a morphism `Bⱼ ⟶ Y` via `Xᵢ ⟶ Bⱼ`. -/
private lemma exact_boundariesHom_kronecker {i j : α} (hij : j + 1 = i) :
    Function.Exact (boundariesHom k Y (X := X) i j) (kronecker k X Y i) := by
  rw [LinearMap.exact_iff]
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ i x
    obtain ⟨a, ha⟩ : ∃ a : X.X i ⟶ Y, (X.linearYonedaObj k Y).iCycles i φ = a := ⟨_, rfl⟩
    have hcyc : X.iCycles i ≫ a = 0 := by
      rw [← ha, ← kronecker_homologyπ, LinearMap.mem_ker.1 hx, comp_zero]
    -- the cocycle vanishes on the cycles `Zᵢ`, so it factors through their cokernel `Xᵢ ⟶ Bⱼ`
    obtain ⟨β, hβ⟩ := CokernelCofork.IsColimit.desc' (X.toBoundariesIsCokernel hij) a hcyc
    exact ⟨β, homologyClassOfComp_eq _ _ β φ (ha.trans hβ.symm)⟩
  · rintro _ ⟨β, rfl⟩
    -- the cycles `Zᵢ` map to zero in `Bⱼ ⊆ Zⱼ ⊆ Xⱼ`, as `Zᵢ ⟶ Xᵢ ⟶ Xⱼ` vanishes
    rw [LinearMap.mem_ker, ← cancel_epi (X.homologyπ i), homologyπ_kronecker_homologyClassOfComp,
      X.iCycles_toBoundaries_assoc, zero_comp, comp_zero]

end Boundaries

section Ext

variable {k : Type*} [CommRing k] [Linear k C] [HasExt.{w} C] {X : ChainComplex C α} {Y : C}

end Ext

section ProjectiveHomologyAt

variable {k : Type*} [Ring k] [Linear k C] {X : ChainComplex C α} {Y : C}

/-- **The universal coefficient theorem in one degree with projective homology below it**: in
degree `i = j + 1`, if the inclusions `Zⱼ ⟶ Xⱼ` and `Zᵢ ⟶ Xᵢ` are split and `Hⱼ(X)` is projective,
then the Kronecker map `Hⁱ(Hom(X, Y)) →ₗ[k] (Hᵢ(X) ⟶ Y)` is bijective over any ring `k`, for every
object `Y`: the boundary sequence `0 ⟶ Bⱼ ⟶ Zⱼ ⟶ Hⱼ(X) ⟶ 0` splits, so every morphism out of `Bⱼ`
extends to `Zⱼ` and hence to `Xⱼ`. -/
theorem kronecker_bijective_of_projective_homology_of_add_one_eq {i j : α} (hij : j + 1 = i)
    [IsSplitMono (X.iCycles j)] [IsSplitMono (X.iCycles i)]
    [Projective (X.homology j)] : Function.Bijective (kronecker k X Y i) := by
  refine ⟨?_, kronecker_surjective_of_isSplitMono _⟩
  -- since `Hⱼ(X)` is projective, `0 ⟶ Bⱼ ⟶ Zⱼ ⟶ Hⱼ(X) ⟶ 0` splits, so `Bⱼ ⟶ Zⱼ` is split mono
  have : IsSplitMono (kernel.ι (X.homologyπ j)) :=
    (boundaries_shortExact (X := X) j).isSplitMono_f_iff_isSplitEpi_g.2 inferInstance
  rw [← LinearMap.ker_eq_bot,
    (exact_boundariesHom_kronecker (k := k) (X := X) (Y := Y) hij).linearMap_ker_eq,
    LinearMap.range_eq_bot]
  exact LinearMap.ext fun β ↦ range_leftComp_le_ker i j
    ⟨retraction (kernel.ι (X.homologyπ j)) ≫ β, IsSplitMono.id_assoc _ _⟩

end ProjectiveHomologyAt

section ProjectiveHomology

variable {k : Type*} [Ring k] [Linear k C] {X : ChainComplex C ℕ} {Y : C}
  [∀ n, Projective (X.X n)]

/-- **The universal coefficient theorem below the first non-projective homology**: for a chain
complex `X` indexed by `ℕ` with projective terms whose homology objects are projective below
degree `n`, the Kronecker map `Hⁿ(Hom(X, Y)) →ₗ[k] (Hₙ(X) ⟶ Y)` is bijective, for every object
`Y`. In particular this holds when `X` is exact below degree `n`. -/
theorem kronecker_bijective_of_projective_homology_lt (n : ℕ)
    (h : ∀ j < n, Projective (X.homology j)) : Function.Bijective (kronecker k X Y n) := by
  cases n with
  | zero => exact kronecker_bijective_of_isIso 0
  | succ n =>
    -- the cycles in degrees `n` and `n + 1` split off and `Hₙ(X)` is projective
    have := X.isSplitMono_iCycles_of_projective_homology_lt (n + 1) h
    have := X.isSplitMono_iCycles_of_projective_homology_lt n
      fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have := h n (Nat.lt_succ_self n)
    exact kronecker_bijective_of_projective_homology_of_add_one_eq rfl

end ProjectiveHomology

section Hereditary

variable {k : Type*} [Ring k] [Linear k C] [∀ V : C, HasProjectiveDimensionLE V 1]
  {X : ChainComplex C ℕ} {Y : C} [∀ n, Projective (X.X n)]

end Hereditary

end TauCeti.ChainComplex
