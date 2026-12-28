/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Complex/RiemannSurface/Divisor/LinearEquivalence.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Cohomology.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Meromorphic
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Trivialization
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Normalize
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Topology.ContinuousOn.PuncturedNhds

/-!
# Divisor sheaves of linearly equivalent divisors

Let `X` be a compact connected Riemann surface and `f` a nonzero meromorphic function on `X`,
with principal divisor `(f)`. Multiplication by `f` sends a meromorphic function `s` with
`(s) ≥ -D` to `f s`, whose divisor is at least `-(D - (f))`. This identifies the divisor sheaves
`𝒪(D) ≅ 𝒪(D - (f))` as sheaves of complex vector spaces, so linearly equivalent divisors have
isomorphic divisor sheaves, and hence isomorphic Čech cohomology in every degree.

The isomorphism is multiplication by the finite part of `f`, followed by the normalization of
divisor sections (filling removable singularities and fixing the values at allowed poles). In
degree `0`, under the identification of `H⁰` with global sections, the induced isomorphism is
that multiplication on global sections.

More generally, a meromorphic function `g` whose order is at least `D - E` everywhere gives a
morphism `𝒪(D) ⟶ 𝒪(E)`, for example `𝒪(D) ⟶ 𝒪(D + P)` when `P` is effective and `(g) ≥ -P`. It is
additive in `g`, is `c` times the inclusion for a constant `c`, commutes with the inclusions
`𝒪(D) ⟶ 𝒪(D')`, and for `g ≠ 0` is the isomorphism `𝒪(D) ≅ 𝒪(D - (g))` followed by an
inclusion. These are the multiplication maps of the proof that every class in `H¹(X, 𝒪(D))`
comes from a Mittag-Leffler distribution (Forster, Theorem 17.3).

Consequently `h⁰` and `h¹` of a divisor sheaf depend only on the linear equivalence class of the
divisor, and so does finite-dimensionality of each cohomology group. These are the
isomorphism-invariance statements consumed by Riemann–Roch for `𝒪(K - D)` and by Serre duality.

## Main definitions

* `TauCeti.RiemannSurface.divisorSheafIsoOfPrincipalDivisorEq`: if `(f) = D - E`, then
  multiplication by `f` gives `𝒪(D) ≅ 𝒪(E)`.
* `TauCeti.RiemannSurface.divisorSheafIsoSubPrincipalDivisor`: `𝒪(D) ≅ 𝒪(D - (f))`.
* `TauCeti.RiemannSurface.divisorSheafIsoOfLinearlyEquivalent`: `𝒪(D) ≅ 𝒪(E)` for linearly
  equivalent `D` and `E`.
* `TauCeti.RiemannSurface.divisorSheafMeromorphicMul`: multiplication by a meromorphic function
  `g` whose order is at least `D - E`, as a morphism `𝒪(D) ⟶ 𝒪(E)`.
* `TauCeti.RiemannSurface.divisorCechCohomologyIsoOfPrincipalDivisorEq` and
  `TauCeti.RiemannSurface.divisorCechCohomologyIsoOfLinearlyEquivalent`: the induced
  isomorphisms `Hⁿ(X, 𝒪(D)) ≅ Hⁿ(X, 𝒪(E))`.

## Main results

* `TauCeti.RiemannSurface.divisorSheafIsoOfPrincipalDivisorEq_zero`,
  `TauCeti.RiemannSurface.divisorSheafIsoOfPrincipalDivisorEq_symm` and
  `TauCeti.RiemannSurface.divisorSheafIsoOfPrincipalDivisorEq_trans`: the isomorphism is the
  identity for `f = 1`, and is compatible with inverses and products of multipliers.
* `TauCeti.RiemannSurface.toMeromorphic_divisorSheafIsoOfPrincipalDivisorEq_hom_app_top`: on
  global sections, viewed as meromorphic functions, the isomorphism is multiplication by `f`.
* `TauCeti.RiemannSurface.divisorSheafMeromorphicMul_add`,
  `divisorSheafMeromorphicMul_comp`, `divisorSheafMeromorphicMul_algebraMap_hom`,
  `divisorSheafMapOfLE_comp_divisorSheafMeromorphicMul` and
  `divisorSheafMeromorphicMul_comp_divisorSheafMapOfLE`: multiplication is additive in the
  multiplier, takes products to composites, is `c` times the inclusion for a constant `c`, and
  commutes with the inclusions of divisor sheaves.
* `TauCeti.RiemannSurface.divisorSections.toChartGerm_divisorSheafMeromorphicMul`: on coordinate
  germs, multiplication by `g` is multiplication by the coordinate germ of `g`.
* `TauCeti.RiemannSurface.divisorSheafIsoOfPrincipalDivisorEq_hom_comp_divisorSheafMapOfLE`:
  multiplication by a nonzero `f` is the isomorphism `𝒪(D) ≅ 𝒪(D - (f))` followed by an
  inclusion.
* `cechCohomologyZeroIso_hom_comp_divisorCechCohomologyIsoOfPrincipalDivisorEq_hom`: in degree
  `0` the isomorphism is multiplication by `f` on global sections.
* `TauCeti.RiemannSurface.finrank_divisorCechCohomology_eq_of_linearlyEquivalent` and
  `TauCeti.RiemannSurface.finiteDimensional_divisorCechCohomology_iff_of_linearlyEquivalent`.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §16 (the sheaves `𝒪_D`, and `𝒪_D ≅ 𝒪_D'` for equivalent divisors) and the proof of Theorem 17.3
  (multiplication maps `𝒪_D ⟶ 𝒪_{D + P}`).
-/

public noncomputable section

open CategoryTheory Filter OnePoint Opposite TopologicalSpace Topology
open TauCeti.Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

open TauCeti.AlgebraicGeometry (WeilDivisor)
open TauCeti.AlgebraicGeometry.WeilDivisor (OrderSystem)

universe u

section Sheaf

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [ConnectedSpace X] [CompactSpace X]

end Sheaf

/-! ### Multiplication by a meromorphic function -/

section Multiplication

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [ConnectedSpace X]

/-- **Multiplication by a meromorphic function, `𝒪_D ⟶ 𝒪_E`.** If the order of the meromorphic
function `g` is at least `D - E` at every point, multiplication by `g` sends sections of `𝒪_D` to
sections of `𝒪_E`. For an effective divisor `P` with `(g) ≥ -P` this is the multiplication map
`𝒪_D ⟶ 𝒪_{D + P}`. It is `divisorSheafGlobalMul` for the finite part of `g`, so it is defined on
the whole surface; `g` may be zero. -/
def divisorSheafMeromorphicMul {D E : WeilDivisor X} (g : MeromorphicFunction X)
    (hg : ∀ x, ((D x - E x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x g) :
    divisorSheaf D ⟶ divisorSheaf E :=
  divisorSheafGlobalMul D E g.finitePart g.meromorphicAt_finitePart fun x ↦
    (hg x).trans_eq (MeromorphicFunction.order_apply x g)

/-- `divisorSheafMeromorphicMul` is `divisorSheafGlobalMul` for the finite part of `g`. -/
theorem divisorSheafMeromorphicMul_def {D E : WeilDivisor X} (g : MeromorphicFunction X)
    (hg : ∀ x, ((D x - E x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x g) :
    divisorSheafMeromorphicMul g hg =
      divisorSheafGlobalMul D E g.finitePart g.meromorphicAt_finitePart
        fun x ↦ (hg x).trans_eq (MeromorphicFunction.order_apply x g) :=
  (rfl)

/-- On a punctured neighbourhood of each point, `divisorSheafMeromorphicMul` sends a section `s`
of `𝒪_D` to `g s`. -/
theorem divisorSheafMeromorphicMul_hom_app_eventuallyEq {D E : WeilDivisor X}
    (g : MeromorphicFunction X)
    (hg : ∀ x, ((D x - E x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x g) (U : Opens X)
    (s : (divisorSheaf D).obj.obj (op U)) (x : U) :
    (divisorSheafSectionsEquiv E U ((divisorSheafMeromorphicMul g hg).hom.app (op U) s)).val
      =ᶠ[𝓝[≠] x] fun y ↦ g.finitePart y * (divisorSheafSectionsEquiv D U s).val y :=
  divisorSheafGlobalMul_hom_app_eventuallyEq _ _ _ U s x

/-- The coordinate germ of `divisorSheafMeromorphicMul g hg s` is the product of the coordinate
germs of `g` and of `s`. -/
@[simp]
theorem divisorSections.toChartGerm_divisorSheafMeromorphicMul {D E : WeilDivisor X}
    (g : MeromorphicFunction X)
    (hg : ∀ x, ((D x - E x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x g) {U : Opens X}
    (s : (divisorSheaf D).obj.obj (op U)) (x : U) :
    divisorSections.toChartGerm E U x (divisorSheafSectionsEquiv E U
        ((divisorSheafMeromorphicMul g hg).hom.app (op U) s)) =
      MeromorphicFunction.toChartGerm x.val g *
        divisorSections.toChartGerm D U x (divisorSheafSectionsEquiv D U s) := by
  set t := divisorSheafSectionsEquiv D U s
  have hm : MeromorphicAt (g.finitePart * Subtype.val.extend t.val 0) x.val :=
    (g.meromorphicAt_finitePart x.val).mul (isDivisorSectionAt_extend t.property x).meromorphicAt
  apply Subtype.ext
  rw [Subring.coe_mul, divisorSections.coe_toChartGerm, divisorSections.coe_toChartGerm,
    MeromorphicFunction.coe_toChartGerm, ← Germ.coe_mul]
  apply Germ.coe_eq.2
  filter_upwards [(tendsto_chartAt_symm_nhdsNE x.val).eventually
      (nhdsWithin_le_nhds (U.isOpen.mem_nhds x.property)),
    (tendsto_chartAt_symm_nhdsNE x.val).eventually (toDivisorSection_eventuallyEq E hm)]
    with z hzU hz
  rw [Function.comp_apply, Pi.mul_apply, Function.comp_apply, Function.comp_apply,
    Subtype.val_injective.extend_apply _ _ (⟨_, hzU⟩ : U), divisorSheafMeromorphicMul_def,
    divisorSheafGlobalMul_hom_app]
  rw [toDivisorSection_apply] at hz
  exact hz

/-- **Additivity in the multiplier.** Multiplication by `g₁ + g₂` is the sum of the
multiplications by `g₁` and by `g₂`. -/
theorem divisorSheafMeromorphicMul_add {D E : WeilDivisor X} (g₁ g₂ : MeromorphicFunction X)
    (hg₁ : ∀ x, ((D x - E x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x g₁)
    (hg₂ : ∀ x, ((D x - E x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x g₂) :
    divisorSheafMeromorphicMul (g₁ + g₂)
        (fun x ↦ (le_min (hg₁ x) (hg₂ x)).trans ((MeromorphicFunction.order x).map_add _ _)) =
      divisorSheafMeromorphicMul g₁ hg₁ + divisorSheafMeromorphicMul g₂ hg₂ := by
  rw [divisorSheafMeromorphicMul_def, divisorSheafMeromorphicMul_def,
    divisorSheafMeromorphicMul_def, ← divisorSheafGlobalMul_add]
  exact divisorSheafGlobalMul_congr _ _ _ _ fun x ↦
    MeromorphicFunction.finitePart_add_eventuallyEq g₁ g₂ x

/-- Multiplication by `g₁ - g₂` is the difference of the multiplications by `g₁` and by `g₂`. -/
theorem divisorSheafMeromorphicMul_sub {D E : WeilDivisor X} (g₁ g₂ : MeromorphicFunction X)
    (hg₁ : ∀ x, ((D x - E x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x g₁)
    (hg₂ : ∀ x, ((D x - E x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x g₂) :
    divisorSheafMeromorphicMul (g₁ - g₂)
        (fun x ↦ (le_min (hg₁ x) (hg₂ x)).trans ((MeromorphicFunction.order x).map_sub _ _)) =
      divisorSheafMeromorphicMul g₁ hg₁ - divisorSheafMeromorphicMul g₂ hg₂ := by
  rw [eq_sub_iff_add_eq, ← divisorSheafMeromorphicMul_add]
  congr 1
  exact sub_add_cancel g₁ g₂

/-- Order bounds of meromorphic multipliers add up along products: if `g₁` and `g₂` satisfy the
bounds `D - E` and `E - F` at `x`, then `g₁ g₂` satisfies the bound `D - F`. -/
theorem sub_le_order_mul {D E F : WeilDivisor X} {g₁ g₂ : MeromorphicFunction X} {x : X}
    (hg₁ : ((D x - E x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x g₁)
    (hg₂ : ((E x - F x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x g₂) :
    ((D x - F x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x (g₁ * g₂) := by
  rw [(MeromorphicFunction.order x).map_mul, ← sub_add_sub_cancel (D x) (E x) (F x),
    WithTop.coe_add]
  exact add_le_add hg₁ hg₂

/-- **Composition.** Multiplying by `g₁` and then by `g₂` is multiplication by `g₁ g₂`. -/
@[reassoc (attr := simp)]
theorem divisorSheafMeromorphicMul_comp {D E F : WeilDivisor X} (g₁ g₂ : MeromorphicFunction X)
    (hg₁ : ∀ x, ((D x - E x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x g₁)
    (hg₂ : ∀ x, ((E x - F x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x g₂) :
    divisorSheafMeromorphicMul g₁ hg₁ ≫ divisorSheafMeromorphicMul g₂ hg₂ =
      divisorSheafMeromorphicMul (g₁ * g₂) fun x ↦ sub_le_order_mul (hg₁ x) (hg₂ x) := by
  rw [divisorSheafMeromorphicMul_def, divisorSheafMeromorphicMul_def,
    divisorSheafMeromorphicMul_def, divisorSheafGlobalMul_comp]
  exact divisorSheafGlobalMul_congr _ _ _ _ fun x ↦
    (MeromorphicFunction.finitePart_mul_eventuallyEq g₁ g₂ x).symm

/-- A constant multiplier satisfies the order bound `D - E` of a multiplication `𝒪_D ⟶ 𝒪_E`
when `D ≤ E`. -/
theorem sub_le_order_algebraMap {D E : WeilDivisor X} (hDE : D ≤ E) (c : ℂ) (x : X) :
    ((D x - E x : ℤ) : WithTop ℤ) ≤
      MeromorphicFunction.order x (algebraMap ℂ (MeromorphicFunction X) c) := by
  rw [MeromorphicFunction.order_apply, MeromorphicFunction.finitePart_algebraMap]
  exact sub_le_meromorphicOrderAt_const hDE c x

/-- **Constant multipliers.** For `D ≤ E`, multiplication by a constant `c` is `c` times the
inclusion `𝒪_D ⟶ 𝒪_E`, as morphisms of the underlying presheaves, whose category is
`ℂ`-linear. -/
theorem divisorSheafMeromorphicMul_algebraMap_hom {D E : WeilDivisor X} (hDE : D ≤ E) (c : ℂ) :
    (divisorSheafMeromorphicMul (algebraMap ℂ (MeromorphicFunction X) c)
      (sub_le_order_algebraMap hDE c)).hom = c • (divisorSheafMapOfLE hDE).hom := by
  rw [← divisorSheafGlobalMul_const_hom hDE c, divisorSheafMeromorphicMul_def]
  congr 1
  exact divisorSheafGlobalMul_congr _ _ _ _ fun x ↦ by
    rw [MeromorphicFunction.finitePart_algebraMap]

/-- For `D ≤ E`, multiplication by `1` is the inclusion `𝒪_D ⟶ 𝒪_E`. -/
@[simp]
theorem divisorSheafMeromorphicMul_one {D E : WeilDivisor X} (hDE : D ≤ E) :
    divisorSheafMeromorphicMul 1
        (fun x ↦ map_one (algebraMap ℂ (MeromorphicFunction X)) ▸ sub_le_order_algebraMap hDE 1 x) =
      divisorSheafMapOfLE hDE := by
  apply Sheaf.hom_ext
  rw [← one_smul ℂ (divisorSheafMapOfLE hDE).hom,
    ← divisorSheafMeromorphicMul_algebraMap_hom hDE 1]
  simp only [map_one]

/-- Multiplication by `g` commutes with the inclusions of divisor sheaves in the source. -/
@[reassoc (attr := simp)]
theorem divisorSheafMapOfLE_comp_divisorSheafMeromorphicMul {D D' E : WeilDivisor X}
    (hDD' : D ≤ D') (g : MeromorphicFunction X)
    (hg : ∀ x, ((D' x - E x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x g) :
    divisorSheafMapOfLE hDD' ≫ divisorSheafMeromorphicMul g hg =
      divisorSheafMeromorphicMul g
        (fun x ↦ (WithTop.coe_le_coe.2 (sub_le_sub_right (hDD' x) _)).trans (hg x)) :=
  divisorSheafMapOfLE_comp_divisorSheafGlobalMul hDD' _ _ _

/-- Multiplication by `g` commutes with the inclusions of divisor sheaves in the target. -/
@[reassoc (attr := simp)]
theorem divisorSheafMeromorphicMul_comp_divisorSheafMapOfLE {D E E' : WeilDivisor X}
    (g : MeromorphicFunction X)
    (hg : ∀ x, ((D x - E x : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order x g) (hEE' : E ≤ E') :
    divisorSheafMeromorphicMul g hg ≫ divisorSheafMapOfLE hEE' =
      divisorSheafMeromorphicMul g
        (fun x ↦ (WithTop.coe_le_coe.2 (sub_le_sub_left (hEE' x) _)).trans (hg x)) :=
  divisorSheafGlobalMul_comp_divisorSheafMapOfLE _ _ _ hEE'

end Multiplication

section Cohomology

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [ConnectedSpace X] [CompactSpace X]

end Cohomology

end TauCeti.RiemannSurface
