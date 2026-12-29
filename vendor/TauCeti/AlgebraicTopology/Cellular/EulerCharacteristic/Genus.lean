/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Cellular/EulerCharacteristic/Genus.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface.Basic
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus

import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.Topology.Algebra.Projectivization
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Product
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
public import TauCeti.Data.Fin.Basic
public import TauCeti.Data.Fin.Tuple.Basic
public import TauCeti.Geometry.Sphere.Connected
public import TauCeti.Topology.Algebra.ConstMulAction
public import TauCeti.Topology.CWComplex.Classical.Image
public import TauCeti.Topology.CWComplex.Comparison

/-!
# The topological genus

The **topological genus** of a space `X` of finite CW type is
`genus X = (2 - χ(X)) / 2`, truncated at `0`, where `χ` is Tau Ceti's finite-CW Euler
characteristic `TauCeti.eulerChar`. This is the genus of a compact connected Riemann surface,
read off its underlying topological surface, hence the namespace `TauCeti.RiemannSurface`; it
needs only the Euler characteristic, so it lives here, below the complex-analytic theory. It is the
same convention as `TauCeti.RibbonGraph.genus` and `TauCeti.PermutationTriple.genus`. It is defined
from the Euler characteristic, not as the analytic genus `dim H¹(X, 𝒪)`; the two agree on compact
Riemann surfaces, but that is not proved here.

The genus is defined on every space of finite CW type, so it returns a value also where it has no
geometric meaning; the identity `χ(X) = 2 - 2 · genus X` holds exactly when `χ(X) ≤ 2` and
`χ(X)` is even (`TauCeti.RiemannSurface.eulerChar_eq_two_sub_two_mul_genus_iff`). For a closed
connected homologically oriented surface `M`, the native computation `χ(M) = 2 - b₁(M)` gives
`χ(M) ≤ 2` and identifies `genus M` with half the first rational Betti number, rounded down
(`TauCeti.HomologicalOrientation.genus_eq_surfaceGenus`); so `χ(M) = 2 - 2 · genus M` holds if and
only if `b₁(M)` is even
(`TauCeti.HomologicalOrientation.eulerChar_eq_two_sub_two_mul_genus_iff_even_finrank`). By
Poincaré duality over `ℚ` the cup pairing on `H¹(M; ℚ)` is nondegenerate, and it is alternating
since the degree is odd, so `b₁(M)` is even
(`TauCeti.HomologicalOrientation.even_finrank_singularHomology_of_odd`). Hence every closed
connected homologically oriented surface has `χ(M) = 2 - 2 · genus M`
(`TauCeti.HomologicalOrientation.eulerChar_eq_two_sub_two_mul_genus`) and `b₁(M) = 2 · genus M`
(`TauCeti.HomologicalOrientation.two_mul_genus_eq_finrank_singularHomology_one`).

## Main definitions

* `TauCeti.RiemannSurface.genus`: the topological genus `((2 - χ(X)) / 2).toNat`.

## Main results

* `TauCeti.RiemannSurface.eulerChar_eq_two_sub_two_mul_genus_iff`: `χ = 2 - 2 · genus` holds if
  and only if `χ ≤ 2` and `χ` is even.
* `TauCeti.RiemannSurface.genus_eq_of_eulerChar_eq`: a space with `χ = 2 - 2g` has genus `g`.
* `TauCeti.RiemannSurface.two_mul_genus_eq_sub_emod`: for `χ ≤ 2`, the identity with its
  parity correction, `2g = 2 - χ - χ % 2`.
* `ContinuousMap.HomotopyEquiv.genus_eq`: the genus is a homotopy invariant.
* `TauCeti.HomologicalOrientation.genus_eq_surfaceGenus`: on a closed connected homologically
  oriented surface, `genus` agrees with `TauCeti.surfaceGenus`, half the first Betti number.
* `TauCeti.HomologicalOrientation.eulerChar_eq_two_sub_two_mul_genus_iff_even_finrank`: on such a
  surface, `χ = 2 - 2 · genus` holds if and only if the first Betti number is even.
* `TauCeti.HomologicalOrientation.eulerChar_eq_two_sub_two_mul_genus`: a closed connected
  homologically oriented surface has `χ = 2 - 2 · genus`.
* `TauCeti.HomologicalOrientation.two_mul_genus_eq_finrank_singularHomology_one`: its first Betti
  number is twice its genus.

## Checks

* `TauCeti.RiemannSurface.genus_torus`: the torus `∀ i : Fin 2, AddCircle (p i)` has `χ = 0` and
  genus `1`; the unhalved `2 - χ` would give `2`.
* `TauCeti.RiemannSurface.genus_eq_two_of_eulerChar_eq_neg_two`: `χ = -2` gives genus `2`, while
  `(-χ / 2).toNat` would give `1`.
* `TauCeti.RiemannSurface.genus_realProjectiveSpace_two` and
  `TauCeti.RiemannSurface.eulerChar_realProjectiveSpace_two_ne_two_sub_two_mul_genus`: the real
  projective plane has `χ = 1` and genus `0`, and `χ = 2 - 2 · genus` fails, since `χ(RP²) = 1` is
  odd.
* `TauCeti.RiemannSurface.genus_onePoint_complex`: the Riemann sphere has genus `0`.

The level-one modular curve has genus `0`: see `TauCeti.ModularGroup.genus_compactifiedQuotient`.

## References

* Rick Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter II §4.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Module

universe u

namespace TauCeti

namespace RiemannSurface

section Genus

variable {X : Type u} [TopologicalSpace X] [FiniteCWType X]

variable (X) in
/-- The **topological genus** of a space of finite CW type: `(2 - χ(X)) / 2`, truncated at `0`,
where `χ` is the finite-CW Euler characteristic `TauCeti.eulerChar`. For a compact connected
Riemann surface this is its genus, with `χ(X) = 2 - 2 · genus X`; on other spaces the value is a
truncation and need not satisfy that identity
(`TauCeti.RiemannSurface.eulerChar_eq_two_sub_two_mul_genus_iff`). -/
def genus : ℕ :=
  ((2 - eulerChar X) / 2).toNat

variable (X) in
/-- The defining formula for the topological genus. -/
theorem genus_def : genus X = ((2 - eulerChar X) / 2).toNat :=
  (rfl)

end Genus

section Checks

end Checks

end RiemannSurface

namespace HomologicalOrientation

open RiemannSurface

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [FiniteCWType M] (o : HomologicalOrientation M E 2) (hn : finrank ℝ E = 2)

include o hn

/-- **The topological genus of a closed oriented surface is half its first Betti number.** On a
compact connected homologically oriented surface of finite CW type, `genus M` equals
`TauCeti.surfaceGenus M`, the dimension of `H₁(M; ℚ)` halved and rounded down. -/
theorem genus_eq_surfaceGenus : genus M = surfaceGenus M := by
  rw [genus_def, o.eulerChar_eq_two_sub_finrank_singularHomology_one hn, surfaceGenus_def]
  omega

/-- **The first Betti number of a closed oriented surface is twice its genus.** A compact
connected homologically oriented surface of finite CW type has `dim H₁(M; ℚ) = 2 · genus M`. -/
theorem two_mul_genus_eq_finrank_singularHomology_one :
    2 * genus M = finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of M)) := by
  rw [o.genus_eq_surfaceGenus hn, surfaceGenus_def]
  -- As above, `𝟙_ (ModuleCat ℚ)` is `ModuleCat.of ℚ ℚ` by definition.
  exact Nat.two_mul_div_two_of_even
    (o.even_finrank_singularHomology_of_odd hn ℚ two_ne_zero odd_one rfl)

end HomologicalOrientation

end TauCeti
