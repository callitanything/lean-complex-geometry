/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/Module/Alternating/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Algebra.Module.Alternating.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Alternating pullbacks and postcompositions

The underlying continuous multilinear map of an alternating pullback is the
multilinear pullback. This identity allows consumers to move between the two APIs
without unfolding their implementations.

Postcomposing a continuous alternating map with the identity continuous linear map
leaves it unchanged.

The two-form `pr₁^* ω₁ + pr₂^* ω₂` on `V × W` pairs `p` with `q` to `ω₁(p.1, q.1) + ω₂(p.2, q.2)`.

Pullback along a continuous linear map is linear, and postcomposition with a continuous linear
map that is semilinear for an additional scalar action is semilinear, over any scalars acting on
the codomain compatibly with the base ring. For instance, complex-valued real alternating forms
form a complex vector space, and these operations are complex-linear or conjugate-linear.

## Main declarations

* `ContinuousAlternatingMap.compContinuousLinearMapLinear`: pullback as a linear map over the
  scalars of the codomain.
* `ContinuousLinearMap.compContinuousAlternatingMapSemilinear`: postcomposition with a semilinear
  map as a semilinear map of alternating maps.
* `ContinuousAlternatingMap.eq_zero_iff_forall_apply_fin_one`: an alternating map of one vector
  vanishes exactly when it vanishes on every vector.
* `ContinuousAlternatingMap.ext_of_subsingleton`: two alternating maps of a subsingleton family
  of vectors agree when they agree on every constant family.
* `ContinuousAlternatingMap.ofSubsingleton_eq_zero_iff`: a linear map read as an alternating map
  of one vector vanishes exactly when the linear map does.
* `ContinuousAlternatingMap.apply_vecCons_swap`: an alternating map of two vectors changes sign
  when they are exchanged.
* `ContinuousAlternatingMap.apply_vecCons_add_right`,
  `ContinuousAlternatingMap.apply_vecCons_smul_right` and
  `ContinuousAlternatingMap.apply_vecCons_neg_right`: an alternating map of two vectors is linear in
  the second vector.
* `ContinuousAlternatingMap.apply_vecCons_neg_left`: it is odd in the first vector.
* `ContinuousAlternatingMap.apply_vecCons_add_smul_add_smul`: an alternating map of two vectors
  displaced by multiples of a third vector.
* `ContinuousAlternatingMap.apply_vecCons_eq_sum_repr`,
  `ContinuousAlternatingMap.apply_vecCons_eq_sum_repr_fin_four`: a two-form in the coordinates of
  a basis, and its six-term form on a four-dimensional space.
* `ContinuousAlternatingMap.apply_vecCons_eq_sum_repr_right`,
  `ContinuousAlternatingMap.apply_vecCons_eq_sum_single_right`: a two-form in the coordinates of
  its second argument, in a basis and in the standard basis of `ι → R`.
* `ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap`: pulling back along
  `A` and then along `B` is pulling back along `A.comp B`.
* `ContinuousAlternatingMap.compContinuousLinearMap_fst_add_snd_apply`: the two-form
  `pr₁^* ω₁ + pr₂^* ω₂` on a product evaluated on two vectors.
* `ContinuousAlternatingMap.map_linearDependent`: an alternating map vanishes on linearly
  dependent families.
-/

public section

namespace ContinuousAlternatingMap

/-- Taking the underlying multilinear map commutes with continuous linear pullback. -/
@[simp] theorem toContinuousMultilinearMap_compContinuousLinearMap
    {R E F G ι : Type*} [Semiring R]
    [AddCommMonoid E] [Module R E] [TopologicalSpace E]
    [AddCommMonoid F] [Module R F] [TopologicalSpace F]
    [AddCommMonoid G] [Module R G] [TopologicalSpace G]
    (φ : F [⋀^ι]→L[R] G) (f : E →L[R] F) :
    (φ.compContinuousLinearMap f).toContinuousMultilinearMap =
      φ.toContinuousMultilinearMap.compContinuousLinearMap (fun _ ↦ f) := (rfl)

variable {A S M M' N ι : Type*} [Semiring A] [Semiring S]
  [AddCommMonoid M] [Module A M] [TopologicalSpace M]
  [AddCommMonoid M'] [Module A M'] [TopologicalSpace M']
  [AddCommMonoid N] [Module A N] [TopologicalSpace N] [ContinuousAdd N]
  [Module S N] [ContinuousConstSMul S N] [SMulCommClass A S N]

/-- A continuous alternating map of two vectors changes sign when they are exchanged. -/
theorem apply_vecCons_swap {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace M]
    [AddCommGroup N] [Module R N] [TopologicalSpace N]
    (f : M [⋀^Fin 2]→L[R] N) (v w : M) : f ![w, v] = -f ![v, w] := by
  simpa using f.map_swap ![v, w] (i := 0) (j := 1) Fin.zero_ne_one

section Coordinates

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N]

end Coordinates

section FinFour

variable {R M N : Type*} [Ring R] [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommGroup N] [Module R N] [TopologicalSpace N]

end FinFour

section CompComp

variable {R M M' M'' F ι : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [TopologicalSpace M]
  [AddCommMonoid M'] [Module R M'] [TopologicalSpace M']
  [AddCommMonoid M''] [Module R M''] [TopologicalSpace M'']
  [AddCommMonoid F] [Module R F] [TopologicalSpace F]

end CompComp

section Prod

variable {R V W N : Type*} [Semiring R]
  [AddCommMonoid V] [Module R V] [TopologicalSpace V]
  [AddCommMonoid W] [Module R W] [TopologicalSpace W]
  [AddCommMonoid N] [Module R N] [TopologicalSpace N] [ContinuousAdd N]

end Prod

end ContinuousAlternatingMap

namespace ContinuousLinearMap

/-- Postcomposing a continuous alternating map with the identity leaves it unchanged. -/
@[simp] theorem id_compContinuousAlternatingMap
    {R E F ι : Type*} [Semiring R]
    [AddCommMonoid E] [Module R E] [TopologicalSpace E]
    [AddCommMonoid F] [Module R F] [TopologicalSpace F]
    (f : E [⋀^ι]→L[R] F) :
    (ContinuousLinearMap.id R F).compContinuousAlternatingMap f = f := by
  ext; simp

variable {A S S₂ M N N' ι : Type*} [Semiring A] [Semiring S] [Semiring S₂]
  [AddCommMonoid M] [Module A M] [TopologicalSpace M]
  [AddCommMonoid N] [Module A N] [TopologicalSpace N] [ContinuousAdd N]
  [Module S N] [ContinuousConstSMul S N] [SMulCommClass A S N]
  [AddCommMonoid N'] [Module A N'] [TopologicalSpace N'] [ContinuousAdd N']
  [Module S₂ N'] [ContinuousConstSMul S₂ N'] [SMulCommClass A S₂ N']

end ContinuousLinearMap
