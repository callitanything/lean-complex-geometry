/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Cohomology/CompactSupport/Duality/Coefficients.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.RestrictScalars
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Manifold
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.CapDuality
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod

import TauCeti.CategoryTheory.Linear.Int
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.QuadraticForm.Dual
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Algebra.Homology.Linear
public import TauCeti.AlgebraicTopology.Cohomology.Cross.Product

/-!
# Poincaré duality for an oriented closed manifold with coefficients in a ring

Let `M` be a compact Hausdorff manifold of dimension `n` with a homological orientation `o`, and
let `k` be a commutative ring. The fundamental class over `k`,
`[M]_k = TauCeti.HomologicalOrientation.fundamentalClassOver k`, is the image of the integral
fundamental class `[M]` in `Hₙ(M; k)` under the change of coefficients `ℤ → k`
(`TopCat.restrictScalarsHomologyMap`), where homology and cohomology over `k` are formed from
singular chains over `k`. This file proves Poincaré duality over `k`: capping with `[M]_k` is a
bijection `Hᵖ(M; k) → H_q(M; k)` for `p + q = n`
(`TauCeti.HomologicalOrientation.bijective_singularCapLinearMap_fundamentalClassOver`).

The integral theorem `TauCeti.HomologicalOrientation.bijective_singularCapAddHom_fundamentalClass`
already gives duality with coefficients in any abelian group, for integral chains; here the
coefficient group is `k`. Restricting cochains over `k` to integral chains is an isomorphism of
cochain complexes, singular homology commutes with restriction of scalars, and the cap product is
compatible with both comparisons (`TopCat.restrictScalarsHomologyMap_comp_map_singularCap`), so the
cap product with `[M]_k` is the integral duality isomorphism between the comparisons.

Over a field `k` this makes the cup pairing `(α, β) ↦ ⟨α ⌣ β, [M]_k⟩` of `Hᵖ(M; k)` with
`H^q(M; k)` nondegenerate
(`TauCeti.HomologicalOrientation.nondegenerate_singularCupPairing_fundamentalClassOver`),
by the duality between cap products and the cup pairing over a field. In a middle degree `p` with
`p + p = n` and `p` odd, and with `2 ≠ 0` in `k`, the cup pairing on `Hᵖ(M; k)` is moreover
alternating, so `Hᵖ(M; k)` and `Hₚ(M; k)` have even dimension
(`TauCeti.HomologicalOrientation.even_finrank_singularCohomology_of_odd`,
`TauCeti.HomologicalOrientation.even_finrank_singularHomology_of_odd`). For `n = 2` this is the
evenness of the first Betti number of a closed oriented surface. For an ordered field and
`n = 2p + d + 1` with `p + d + 1` even, this discharges the nondegeneracy hypothesis of the
computation of the indices of inertia of the cup pairing on `Sᵈ⁺¹ × M` against `[Sᵈ⁺¹] × [M]_k`:
both are `dim Hᵖ(M; k)`
(`TauCeti.HomologicalOrientation.sigPos_singularCupPairing_sphere_fundamentalClassOver` and
`TauCeti.HomologicalOrientation.sigNeg_singularCupPairing_sphere_fundamentalClassOver`).
For a closed oriented three-manifold `Y` with finite-dimensional real cohomology, `k = ℝ`, `d = 0`
and `p = 1`, this is `b₂⁺ = b₂⁻ = b₁(Y)` for the real cup pairing of `S¹ × Y` against
`[S¹] × [Y]_ℝ`.

A map `f : M → N` of compact oriented `n`-manifolds with `N` preconnected carries `[M]_k` to
`deg f • [N]_k` (`TauCeti.HomologicalOrientation.map_fundamentalClassOver_eq_degree_smul`), so by
naturality of the Kronecker pairing `⟨f^*α, [M]_k⟩ = deg f • ⟨α, [N]_k⟩` for `α ∈ Hⁿ(N; k)`
(`singularKronecker_singularCohomologyMap_fundamentalClassOver_eq_degree_smul`), and by
naturality of the cup pairing `⟨f^*α ⌣ f^*β, [M]_k⟩ = deg f • ⟨α ⌣ β, [N]_k⟩`
(`singularCupPairing_singularCohomologyMap_fundamentalClassOver_eq_degree_smul`).
In particular a self-map of degree one, such as an orientation-preserving homeomorphism, is an
isometry of the cup pairing on the middle cohomology
(`TauCeti.HomologicalOrientation.isIsometry_singularCohomologyMap_of_degree_eq_one`). On a closed
oriented surface over a field with `2 ≠ 0` that pairing on `H¹(M; k)` is nondegenerate and
alternating, so the action of such a map on `H¹(M; k)` is symplectic.

**The fundamental class of `Sᵈ⁺¹ × M`.** Over a field, `[M]_k` is nonzero on a nonempty `M`, since
the unit of `H⁰(M; k)` pairs nontrivially against it
(`TauCeti.HomologicalOrientation.fundamentalClassOver_ne_zero`), so on a connected `M` it is a
fundamental class (`TauCeti.HomologicalOrientation.isFundamentalClass_fundamentalClassOver`). For
connected `M`, the cross product `[Sᵈ⁺¹] × [M]_k` is then a fundamental class of the connected
product (`TauCeti.IsFundamentalClass.singularHomologyTopCatSphereGenerator_singularHomologyCross`).
A homeomorphism `e : X ≃ₜ Sᵈ⁺¹ × M` carries it to a fundamental class of `X`
(`TauCeti.IsFundamentalClass.map_homeomorph`), and every top class of the connected manifold `X` is
a unique multiple of that class. So for every homological orientation of `X`, whatever its manifold
structure, its fundamental class over `k` is a nonzero multiple `c e⁻¹_*([Sᵈ⁺¹] × [M]_k)`
(`HomologicalOrientation.exists_ne_zero_fundamentalClassOver_eq_smul_singularHomologyCross`); for
`X = Sᵈ⁺¹ × M` and `e` the identity it is `c ([Sᵈ⁺¹] × [M]_k)`. Pulling back along `e⁻¹`, which is
an isomorphism on cohomology, identifies the quadratic form of the cup pairing against `e⁻¹_* z`
with that of the cup pairing on `Sᵈ⁺¹ × M` against `z`
(`TopCat.equivalent_toQuadraticMap_singularCupPairing_map`), and scaling the cup pairing by `c`
keeps or exchanges its two indices of inertia, according to the sign of `c`, and these are equal.
Hence both indices of inertia of the cup pairing against `[X]_k` are `dim Hᵖ(M; k)`
(`TauCeti.HomologicalOrientation.sigPos_singularCupPairing_fundamentalClassOver_of_homeomorph`,
`TauCeti.HomologicalOrientation.sigNeg_singularCupPairing_fundamentalClassOver_of_homeomorph`). For
a closed connected oriented three-manifold `Y` with finite-dimensional real cohomology, `k = ℝ`,
`d = 0` and `p = 1`, this is `b₂⁺(X) = b₂⁻(X) = b₁(Y)` for the real intersection form of either
orientation of any manifold `X` homeomorphic to `S¹ × Y`, such as `(ℝ / Tℤ) × Y`
(`TauCeti.AlgebraicTopology.Cohomology.AddCircle.IntersectionForm`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Theorem 3.30 and Proposition 3.38.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Module

namespace TauCeti.HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

section CommRing

variable {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n) (k : Type)
  [CommRing k]

/-- **Poincaré duality with coefficients in a commutative ring.** For a compact Hausdorff manifold
`M` without boundary of dimension `n` with a homological orientation, and a commutative ring `k`,
capping with the fundamental class `[M]_k ∈ Hₙ(M; k)` over `k` is a bijection
`Hᵖ(M; k) → H_q(M; k)` for `p + q = n`, with homology and cohomology formed from singular chains
over `k`. -/
theorem bijective_singularCapLinearMap_fundamentalClassOver [CompactSpace M] {p q : ℕ}
    (h : p + q = n) :
    Function.Bijective ((TopCat.of M).singularCapLinearMap k h (o.fundamentalClassOver hn k)) := by
  -- The integral duality theorem is stated for the `ℤ`-linear structure of a preadditive
  -- category, the comparison for that of a category of modules; they agree by uniqueness.
  have hPD (_ : Linear ℤ (ModuleCat.{0} ℤ)) [MonoidalLinear ℤ (ModuleCat.{0} ℤ)] :
      Function.Bijective fun β : (TopCat.of M).singularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          ((ModuleCat.restrictScalars (Int.castRingHom k)).obj (𝟙_ (ModuleCat k))) p ↦
        ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ _).hom p q n h β).hom
          (o.fundamentalClass hn) := by
    obtain rfl := Subsingleton.elim ‹Linear ℤ (ModuleCat.{0} ℤ)› Linear.preadditiveIntLinear
    exact (congrArg Function.Bijective (funext fun β ↦ TopCat.singularCapAddHom_apply ℤ
      (ρ_ _).inv (ρ_ _).hom (TopCat.of M) h (o.fundamentalClass hn) β)).mp
        (o.bijective_singularCapAddHom_fundamentalClass hn _ p q h)
  -- The two comparisons, read with the carriers of the cohomology and homology over `k`, which
  -- are those of their restrictions of scalars.
  have hT : Function.Bijective fun α : (TopCat.of M).singularCohomology (𝟙_ (ModuleCat k)) k
      (𝟙_ (ModuleCat k)) p ↦ (TopCat.of M).restrictScalarsCohomologyMap (Int.castRingHom k)
        (ModuleCat.uliftUnitToRestrictScalars _) p α :=
    ConcreteCategory.bijective_of_isIso ((TopCat.of M).restrictScalarsCohomologyMap
      (Int.castRingHom k) (ModuleCat.uliftUnitToRestrictScalars _) p)
  have hΘ : Function.Bijective fun x ↦ @id (((singularHomologyFunctor (ModuleCat k) q).obj
      (𝟙_ (ModuleCat k))).obj (TopCat.of M))
        ((TopCat.of M).restrictScalarsHomologyMap (Int.castRingHom k) (𝟙 _) q x) :=
    ConcreteCategory.bijective_of_isIso ((TopCat.of M).restrictScalarsHomologyMap
      (Int.castRingHom k) (𝟙 _) q)
  convert hΘ.comp ((hPD ModuleCat.instLinear).comp hT) using 1
  funext α
  rw [TopCat.singularCapLinearMap_apply, fundamentalClassOver_def]
  exact ConcreteCategory.congr_hom ((TopCat.of M).restrictScalarsHomologyMap_comp_map_singularCap
    (Int.castRingHom k) (ModuleCat.uliftUnitToRestrictScalars _) p q n h α) (o.fundamentalClass hn)

end CommRing

section Field

variable {n : ℕ} (o : HomologicalOrientation M E n) (hn : finrank ℝ E = n) {k : Type} [Field k]

include o hn in
variable (k) in
/-- **The middle homology of odd degree of a closed oriented manifold has even dimension.** For
a compact Hausdorff manifold `M` of dimension `n = 2p` with a homological orientation, `p` odd and
a field `k` with `2 ≠ 0`, `finrank k Hₚ(M; k)` is even. For `n = 2` this is the evenness of the
first Betti number of a closed oriented surface. -/
theorem even_finrank_singularHomology_of_odd [CompactSpace M] (h2 : (2 : k) ≠ 0) {p : ℕ}
    (hp : Odd p) (h : p + p = n) :
    Even (finrank k
      (((singularHomologyFunctor (ModuleCat k) p).obj (𝟙_ (ModuleCat k))).obj (TopCat.of M))) :=
  (TopCat.of M).even_finrank_singularHomology_of_injective_singularCapLinearMap k h2 hp h _
    (o.bijective_singularCapLinearMap_fundamentalClassOver hn k h).1

end Field

section Degree

variable {N F : Type} [TopologicalSpace N] [T2Space N] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [ChartedSpace F N] {n : ℕ} (o : HomologicalOrientation M E n)
  (o' : HomologicalOrientation N F n) (hn : finrank ℝ E = n) (k : Type) [CommRing k]
  [CompactSpace M]

end Degree

section Prod

/-! ### The fundamental class of a space homeomorphic to `Sᵈ⁺¹ × M` -/

variable [CompactSpace M] [ConnectedSpace M] {n : ℕ} (o : HomologicalOrientation M E n)
  (hn : finrank ℝ E = n) {k : Type} [Field k] {d N : ℕ} {X E' : Type} [TopologicalSpace X]
  [T2Space X] [CompactSpace X] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [ChartedSpace E' X] (oX : HomologicalOrientation X E' N) (hX : finrank ℝ E' = N)
  (e : X ≃ₜ TopCat.sphere.{0} (d + 1) × M) (h : d + 1 + n = N)

end Prod

section Signature

variable {k : Type} [Field k] [CompactSpace M] {d p : ℕ}
  (o : HomologicalOrientation M E (p + p + (d + 1))) (hn : finrank ℝ E = p + p + (d + 1))

variable [LinearOrder k] [IsStrictOrderedRing k]

variable [ConnectedSpace M] {X E' : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' X]
  (oX : HomologicalOrientation X E' (p + p + (d + 1) + (d + 1)))
  (hX : finrank ℝ E' = p + p + (d + 1) + (d + 1)) (e : X ≃ₜ TopCat.sphere.{0} (d + 1) × M)

end Signature

end TauCeti.HomologicalOrientation
