/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/SmoothSingular/DeRham/Betti.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Genus
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Coefficients
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Manifold
import TauCeti.Geometry.Manifold.DeRham.DegreeZero

/-!
# De Rham Betti numbers of closed oriented manifolds

Let `M` be a compact Hausdorff smooth manifold without boundary, of dimension `n + 1`, with a
smooth orientation `o`. The de Rham theorem (`TauCeti.deRhamEquiv`) identifies the de Rham
cohomology `Hᵖ_dR(M)` with the singular cohomology `Hᵖ(M; ℝ)`, and Poincaré duality over the field
`ℝ` (`TauCeti.HomologicalOrientation.bijective_singularCapLinearMap_fundamentalClassOver`, for the
homological orientation `TauCeti.Manifold.Orientation.toHomologicalOrientation` of `o`) identifies
`Hᵖ(M; ℝ)` with the singular homology `H_q(M; ℝ)` for `p + q = n + 1`. So the de Rham Betti
numbers are the real singular Betti numbers of the dual degree
(`TauCeti.Manifold.Orientation.finrank_deRhamCohomology_eq_finrank_singularHomology`):

`dim Hᵖ_dR(M) = dim H_q(M; ℝ)`,  `p + q = n + 1`.

**Closed oriented surfaces.** If `M` is moreover a connected surface, then `M` has finite CW type
(`TauCeti.FiniteCWType.of_isManifold`), its Euler characteristic is
`χ(M) = 1 - dim H₁(M; ℝ) + dim H₂(M; ℝ)` (`TauCeti.eulerChar_eq_one_sub_finrank_add_finrank`), and
`χ(M) = 2 - 2g` for its topological genus `g = TauCeti.RiemannSurface.genus M`
(`TauCeti.HomologicalOrientation.eulerChar_eq_two_sub_two_mul_genus`). Duality gives
`dim H₂(M; ℝ) = dim H⁰_dR(M) = 1` (`TauCeti.finrank_deRhamCohomology_zero`) and
`dim H₁(M; ℝ) = dim H¹_dR(M)`. Hence the first de Rham Betti number of a closed connected oriented
surface is twice its genus
(`TauCeti.Manifold.Orientation.finrank_deRhamCohomology_one_eq_two_mul_genus`):

`dim H¹_dR(M) = 2g`.

Together with `dim H⁰_dR(M) = 1` and `dim H²_dR(M) = 1`
(`TauCeti.finrank_deRhamCohomology_top`), this is the de Rham cohomology of a closed oriented
surface of genus `g`. It is the dimension count behind the moduli torus of flat `U(1)`-connections
over the surface, `H¹_dR(M) / 2π H¹(M; ℤ) ≅ (ℝ / 2πℤ)^(2g)`.

## Main results

* `TauCeti.Manifold.Orientation.finrank_deRhamCohomology_eq_finrank_singularHomology`: on a closed
  oriented manifold of dimension `n + 1`, `dim Hᵖ_dR(M) = dim H_q(M; ℝ)` for `p + q = n + 1`.
* `TauCeti.Manifold.Orientation.finrank_deRhamCohomology_one_eq_two_mul_genus`: on a closed
  connected oriented surface of genus `g`, `dim H¹_dR(M) = 2g`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §5 (the Mayer–Vietoris argument and Poincaré duality).
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Theorem 2.44 and §3.3.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Module
open scoped Manifold ContDiff

namespace TauCeti.Manifold.Orientation

variable {M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **De Rham Betti numbers are real singular Betti numbers of the dual degree.** On a compact
Hausdorff smooth manifold `M` without boundary of dimension `n + 1` with an orientation,
`dim Hᵖ_dR(M) = dim H_q(M; ℝ)` whenever `p + q = n + 1`: the de Rham theorem identifies `Hᵖ_dR(M)`
with `Hᵖ(M; ℝ)`, and capping with the real fundamental class identifies that with `H_q(M; ℝ)`. -/
theorem finrank_deRhamCohomology_eq_finrank_singularHomology {n : ℕ}
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) M (Fin (n + 1))) (hn : finrank ℝ E = n + 1)
    {p q : ℕ} (h : p + q = n + 1) :
    finrank ℝ (deRhamCohomology 𝓘(ℝ, E) M p) =
      finrank ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) q).obj (ModuleCat.of ℝ ℝ)).obj
        (TopCat.of M)) :=
  (deRhamEquiv 𝓘(ℝ, E) M p).finrank_eq.trans (LinearEquiv.ofBijective _
    ((o.toHomologicalOrientation hn).bijective_singularCapLinearMap_fundamentalClassOver hn ℝ
      h)).finrank_eq

end TauCeti.Manifold.Orientation
