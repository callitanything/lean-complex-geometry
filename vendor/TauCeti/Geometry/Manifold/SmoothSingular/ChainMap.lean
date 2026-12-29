/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/SmoothSingular/ChainMap.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.Basic

/-!
# Naturality of smooth singular chain maps and subsingleton comparison

Passing `TauCeti.smoothSingularSubcomplexMap_ι` through `SSet.chainComplexFunctor` shows that
pushing smooth singular chains forward along a smooth map and then including into continuous
singular chains agrees with including first and then pushing forward
(`TauCeti.chainComplexMap_smoothSingularSubcomplexMap_ι`).

On a subsingleton manifold, the inclusion of smooth singular simplices is an isomorphism, so the
induced map of chain complexes is an isomorphism, hence a chain homotopy equivalence
(`TauCeti.smoothSingularChainHomotopyEquivOfSubsingleton`) for any preadditive coefficient
category with coproducts and a quasi-isomorphism
(`TauCeti.quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_subsingleton`) when
`[CategoryWithHomology C]` holds.
-/

public section

noncomputable section

open CategoryTheory Limits
open scoped Manifold ContDiff

universe u v w

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {J₁ : ModelWithCorners ℝ E₁ H₁} {N₁ : Type u} [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{u} C]

/-- On a subsingleton charted space, the inclusion of smooth singular chains into singular chains
is a quasi-isomorphism. -/
instance quasiIso_chainComplexMap_smoothSingularSubcomplex_ι_of_subsingleton [Subsingleton M]
    {C : Type v} [Category.{w} C] [Preadditive C] [HasCoproducts.{u} C]
    [CategoryWithHomology C] (R : C) :
    QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I M).ι R) :=
  inferInstance

end TauCeti
