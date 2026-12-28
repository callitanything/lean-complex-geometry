/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/LocalHomology/FlatCoefficients.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.FlatBaseChange
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree

/-!
# Top homology of a closed oriented manifold with flat coefficients

Let `M` be a compact connected manifold of dimension `n` with a homological orientation, and let
`k` be a commutative ring that is flat over `ℤ`, for instance a field of characteristic zero.
The integral fundamental class generates `Hₙ(M; ℤ) ≅ ℤ`, and flat base change
`k ⊗[ℤ] Hₙ(M; ℤ) ≅ Hₙ(M; k)` (`TauCeti.singularHomologyTensorIso`) carries this to the
coefficients `k`. Hence:

* if `k` is moreover nontrivial, the top homology `Hₙ(M; k)` has rank one
  (`TauCeti.HomologicalOrientation.finrank_singularChains_homology_eq_one`);
* a self-map `f` of `M` acts on `Hₙ(M; k)` by multiplication by its degree
  (`TauCeti.HomologicalOrientation.singularHomologyMap_eq_degree_smul_id`), the base change of
  the integral statement `TauCeti.HomologicalOrientation.singularHomologyMap_eq_degree_smul`.

For `k = ℚ` the first statement is also a consequence of
`TauCeti.HomologicalOrientation.rationalFundamentalClassEquiv`.

## References

* A. Hatcher, *Algebraic Topology*, Sections 2.2, 3.3 and 3.A.
-/

public section

noncomputable section

open CategoryTheory Module
open scoped TensorProduct

namespace TauCeti.HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hE : finrank ℝ E = n)

include o hE in
/-- **The top homology of a closed oriented manifold has rank one.** Over a commutative ring `k`
with the strong rank condition that is flat over `ℤ`, such as a field of characteristic zero,
`Hₙ(M; k)` has rank one. -/
theorem finrank_singularChains_homology_eq_one (k : Type) [CommRing k] [StrongRankCondition k]
    [Module.Flat ℤ k] :
    finrank k (((singularChains k).obj (TopCat.of M)).homology n) = 1 := by
  let e : ℤ ≃ₗ[ℤ] ((singularChains ℤ).obj (TopCat.of M)).homology n :=
    o.intFundamentalClassEquiv hE
  have : Module.Free ℤ (((singularChains ℤ).obj (TopCat.of M)).homology n) := .of_equiv e
  rw [← (singularHomologyTensorIso ℤ k (TopCat.of M) n).toLinearEquiv.finrank_eq,
    Module.finrank_baseChange, ← e.finrank_eq, finrank_self]

end TauCeti.HomologicalOrientation
