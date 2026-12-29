/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Algebra/Lie/ExteriorPower.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.LinearAlgebra.Alternating.Derivation
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Derivation.OfEnd
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Lie actions on exterior powers

An endomorphism of a module acts infinitesimally on an exterior power by applying the
endomorphism to one factor at a time. This construction is linear in the endomorphism and carries
commutators to commutators, hence defines a Lie algebra representation. It is the restriction to
`⋀[K]^d V` of the derivation `ExteriorAlgebra.derivationOfEnd K V f` of the exterior algebra, so it
is a derivation of the wedge product. In degree `Module.finrank K V` of a free module it is
multiplication by the trace of the endomorphism: the infinitesimal form of the action of `⋀ⁿ f` by
`det f`. For a finite free module this degree is the top exterior power; for an infinite free
module it is degree zero and the trace is zero.

## Main definitions

* `exteriorPower.lieMap`: the natural Lie action of `Module.End K V` on `⋀[K]^d V`.

## Main results

* `ExteriorAlgebra.derivationOfEnd_apply_coe`: on `⋀[K]^d V` the derivation of the exterior algebra
  induced by `f` is `exteriorPower.lieMap d f`.
* `exteriorPower.lieMap_apply_ιMulti`: the action on a decomposable wedge is the sum of the terms
  obtained by applying the endomorphism to one factor.
* `exteriorPower.lieMap_two_apply_ιMulti`: on two-vectors this is the derivation rule
  `f (u ∧ w) = f u ∧ w + u ∧ f w`.
* `exteriorPower.lieMap_wedge`: the Leibniz rule `f (x ∧ y) = f x ∧ y + x ∧ f y`.
* `exteriorPower.lieMap_finrank_apply`: in degree `Module.finrank K V` (the top exterior power
  when `V` is finite), `f` acts by `trace f`.
* `LinearMap.alternatingDerivation_eq_trace_smul`: consequently, `A` acts as a derivation on
  alternating maps of degree `Module.finrank K V` by its trace,
  `∑ᵢ f(v₁, …, A vᵢ, …, vₙ) = trace A • f(v₁, …, vₙ)`.
* `exteriorPower.wedgePairing_lieMap_add_wedgePairing_lieMap`: similarly, for a pairing of
  complementary exterior powers, `⟨f x, y⟩ + ⟨x, f y⟩ = trace f * ⟨x, y⟩`.
-/

public section

namespace exteriorPower

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- The infinitesimal action of endomorphisms on an exterior power: the restriction of the
derivation `ExteriorAlgebra.derivationOfEnd K V f` of the exterior algebra to `⋀[K]^d V`. -/
noncomputable def lieMap (d : ℕ) :
    Module.End K V →ₗ⁅K⁆ Module.End K (⋀[K]^d V) where
  toFun f := (ExteriorAlgebra.derivationOfEnd K V f : Module.End K (ExteriorAlgebra K V)).restrict
    fun _ ↦ ExteriorAlgebra.derivationOfEnd_mem_exteriorPower f
  map_add' f g := LinearMap.ext fun x ↦ Subtype.ext <| by simp
  map_smul' r f := LinearMap.ext fun x ↦ Subtype.ext <| by simp
  map_lie' {f g} := LinearMap.ext fun x ↦ Subtype.ext <| by
    simp only [LinearMap.coe_restrict_apply]
    rw [LieHom.map_lie]
    simp [Ring.lie_def]

/-- **On an exterior power, the derivation induced by `f` is the infinitesimal action**
`exteriorPower.lieMap d f`. -/
theorem _root_.ExteriorAlgebra.derivationOfEnd_apply_coe (f : Module.End K V) {d : ℕ}
    (x : ⋀[K]^d V) :
    (ExteriorAlgebra.derivationOfEnd K V f : Module.End K (ExteriorAlgebra K V)) x =
      lieMap d f x := by
  rfl

/-- An endomorphism acts on a decomposable wedge by acting on one factor at a time. -/
@[simp]
theorem lieMap_apply_ιMulti (d : ℕ) (f : Module.End K V) (v : Fin d → V) :
    lieMap d f (ιMulti K d v) =
      ∑ i : Fin d, ιMulti K d (Function.update v i (f (v i))) :=
  Subtype.ext <| by
    simp [← ExteriorAlgebra.derivationOfEnd_apply_coe, ExteriorAlgebra.derivationOfEnd_ιMulti]

/-- On two-vectors an endomorphism acts by the derivation rule `f (u ∧ w) = f u ∧ w + u ∧ f w`. -/
theorem lieMap_two_apply_ιMulti (f : Module.End K V) (u w : V) :
    lieMap 2 f (ιMulti K 2 ![u, w]) = ιMulti K 2 ![f u, w] + ιMulti K 2 ![u, f w] := by
  rw [lieMap_apply_ιMulti, Fin.sum_univ_two]
  congr 2 <;> ext i <;> fin_cases i <;> rfl

end exteriorPower
