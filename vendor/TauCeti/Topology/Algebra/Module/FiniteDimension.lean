/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/Module/FiniteDimension.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Algebra.Star.Module
public import Mathlib.Topology.Algebra.Star
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Mathlib.Topology.Algebra.Module.Star
-- Private: `Subspace.dual_finrank_eq` is used only inside proofs.
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Topology.Algebra.Module.Multilinear.ModuleTopology

/-!
# Finite-dimensional topological vector spaces

A compatible star operation on a finite-dimensional Hausdorff topological vector space over a
complete trivially starred field is continuous (`FiniteDimensional.continuousStar`).

The linear-map conversion API preserves composition and recovers a continuous linear map after
forgetting continuity. `LinearMap.toContinuousLinearMap_coe` only needs finite dimension on the
source. `LinearMap.toContinuousLinearMap_comp` needs finite dimension on the source and
intermediate space; the target may be any topological vector space.
`Module.End.toContinuousLinearMap_apply` identifies the values of an endomorphism and its
continuous version.
A linear map `T` on the algebraic dual of a finite-dimensional normed space is read as the
continuous linear map `LinearMap.compCoeStrongDual T` on the continuous dual
(`LinearMap.compCoeStrongDual_apply`).

Since every linear functional on a finite-dimensional Hausdorff topological vector space is
continuous, the continuous dual `E →L[𝕜] 𝕜` has the same dimension as `E`:
`ContinuousLinearMap.dual_finrank_eq`.
For a basis `b` of the continuous dual, `Module.Basis.predualVector` represents coordinate `i`
as evaluation at a primal vector (`Module.Basis.apply_predualVector`), through the inverse
double-dual evaluation map. Every vector `v` is the combination `∑ᵢ bᵢ(v) • b.predualVector i` of
these vectors (`Module.Basis.sum_apply_smul_predualVector`).

A continuous linear map into a finite-dimensional Hausdorff topological vector space, from a space
of the same `finrank`, is invertible as soon as it is injective
(`ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq`): the inverse is linear on a
finite-dimensional Hausdorff space, hence continuous.

Continuous `𝕜`-linear maps from a finite-dimensional space into a space that is finite-dimensional
over a second division ring `𝕜'`, acting continuously and commuting with `𝕜`, form a
finite-dimensional space over `𝕜'`, for instance over `ℂ` for real-linear maps into a complex
space (`ContinuousLinearMap.finiteDimensional_of_smulCommClass`). No topology on the scalars and
no relation between `𝕜` and `𝕜'` is needed.

A multilinear map `f : MultilinearMap (RingHom.id
𝕜) M N` on finitely many finite-dimensional Hausdorff
topological vector spaces over a complete nontrivially normed field is continuous when addition
and scalar multiplication are continuous in the codomain:
`MultilinearMap.continuous_of_finiteDimensional`. The codomain need only be an additive
commutative monoid. No norm is required on the domain modules or codomain, and no bound on the
map is assumed.

This is the multilinear companion of `LinearMap.continuous_of_finiteDimensional`. Mathlib's
`MultilinearMap.continuous_of_bound` asks for an explicit bound, which is exactly what one does
not have when the multilinear map arrives from algebra — a tensor or symmetric-power
construction, say — rather than from analysis. In particular alternating maps on such a space
are the same as continuous alternating maps: `AlternatingMap.toContinuousAlternatingMap` is the
alternating companion of `LinearMap.toContinuousLinearMap`.

Continuous multilinear and continuous alternating maps between finite free modules over a
Noetherian ring form finite modules, `ContinuousMultilinearMap.instModuleFinite` and
`ContinuousAlternatingMap.instModuleFinite`, the multilinear and alternating companions of
Mathlib's `ContinuousLinearMap.instModuleFinite`. No topological assumption beyond what makes them
a module is needed: they embed linearly into the finite module of multilinear maps. Over a field
this says that spaces of continuous multilinear maps between finite-dimensional spaces are
finite-dimensional.

In the same setting every seminorm on a finite-dimensional Hausdorff topological vector space is
continuous: `Seminorm.continuous_of_finiteDimensional`. Such a seminorm is dominated by a multiple
of the sup norm of the coordinates in a basis, and those coordinates are continuous. This is how a
norm defined by algebra, such as the spectral norm of a finite field extension, is compared with a
topology given in advance.

The inverse of the continuous coordinate equivalence `Module.Basis.equivFunL` of a finite
basis `v` sends a coordinate vector `x` to the linear combination `∑ i, x i • v i`:
`Module.Basis.equivFunL_symm_apply`, the continuous counterpart of
`Module.Basis.equivFun_symm_apply`. Over a field with a continuous star, the conjugation of the
coordinates `Module.Basis.coordConj` is continuous: `Module.Basis.coordConjL`.
The matrix of a continuous endomorphism in a finite basis `b` is a continuous linear map
`ContinuousLinearMap.toMatrixCLM b : (E →L[𝕜] E) →L[𝕜] Matrix ι ι 𝕜`, whose determinant is the
determinant of the endomorphism (`ContinuousLinearMap.det_toMatrixCLM`). On a finite free module
over a stably finite semiring, a right inverse of a continuous endomorphism is a left inverse:
`ContinuousLinearMap.comp_eq_one_comm`, the continuous companion of `LinearMap.comp_eq_id_comm`.
A composition `S ∘ T` of continuous linear maps expands in the products `b l ∘ a k` of finite
bases `b` and `a` of the spaces of continuous linear maps containing `S` and `T`, with the products
of their coordinates as coefficients: `ContinuousLinearMap.comp_eq_sum_coord`.
Every continuous linear map `L : E →L[𝕜] G` out of a finite-dimensional space is the finite sum
of the rank-one maps `eᵏ ⊗ L(eₖ)`, `w ↦ eᵏ(w) L(eₖ)` (`ContinuousLinearMap.smulRight`), over a
basis `(eₖ)` of `E` with coordinate functionals `(eᵏ)` (`Module.Basis.sum_coord_smulRight`). So a
linear map out of `E →L[𝕜] G` is determined by its values on the rank-one maps `ξ ⊗ v`
(`LinearMap.ext_smulRight`), and a linear map out of `E →L[𝕜] E' →L[𝕜] G` by its values on the
rank-one maps `ξ ⊗ η ⊗ v` (`LinearMap.ext_smulRight_smulRight`). A continuous functional `ξ` is
`∑ₖ ξ(eₖ) eᵏ` (`Module.Basis.sum_apply_smul_coord_toContinuousLinearMap`). Likewise a continuous
multilinear map `A : E × ⋯ × E → G` is the sum of the rank-one maps
`e^{k₁} ⊗ ⋯ ⊗ e^{kₘ} ⊗ A(e_{k₁}, …, e_{kₘ})` (`ContinuousMultilinearMap.sum_smulRight_apply_basis`,
also for different spaces in each argument), so a linear map out of these multilinear maps is
determined by its values on the rank-one maps `ξ₁ ⊗ ⋯ ⊗ ξₘ ⊗ v`, built with
`ContinuousMultilinearMap.mkPiRing` (`LinearMap.ext_mkPiRing_compContinuousLinearMap`).

A closed subspace `S` of finite codimension has a topological complement inside every dense
subspace `D`: `Submodule.exists_le_isTopCompl_of_dense`. Consequently `S ⊔ D` is the whole space
(`Submodule.sup_eq_top_of_dense`) and `S ⊓ D` is dense in `S`
(`Submodule.closure_inf_eq_of_dense`). For instance, an ideal of finite codimension in a Banach
algebra all of whose ideals are closed is generated by its intersection with a dense subalgebra.

A linear map with dense range out of a finite-dimensional space into a Hausdorff topological
vector space is surjective, since its range is finite-dimensional and therefore closed:
`LinearMap.surjective_of_denseRange`. For an algebra map `f : A → B` with dense range into a
topological `K`-algebra, this makes `A ⧸ (J ∩ A) → B ⧸ J` bijective whenever `B ⧸ J` is Hausdorff
and `A ⧸ (J ∩ A)` is finite over `K`: `Ideal.quotientMapₐ_bijective_of_denseRange`.
A dense-range linear map into a finite-dimensional Hausdorff space sends spanning sets to
spanning sets over the larger field, even when it is only linear over the smaller ring:
`DenseRange.span_image_eq_top`.

A linear map `Λ` vanishing on the kernel of a continuous linear map `J` into a finite-dimensional
Hausdorff topological vector space is continuous, since it factors through the finite-dimensional
range of `J`: `LinearMap.continuous_of_ker_le_ker`. No topological assumption on the domain is
needed.

An injective continuous affine map with finite-dimensional domain is a closed embedding, hence
proper: `ContinuousAffineMap.isClosedEmbedding_of_injective`, the affine companion of Mathlib's
`LinearMap.isClosedEmbedding_of_injective`.

Every action by `𝕜`-linear maps on a finite-dimensional Hausdorff topological vector space over a
complete nontrivially normed field `𝕜` is by continuous maps:
`FiniteDimensional.continuousConstSMul`. This is not an instance, since the field cannot be inferred
from the action. It is one for the action of the linear automorphisms themselves, where the type
`E ≃ₗ[𝕜] E` names the field (`LinearEquiv.continuousConstSMul`), and so, through
`TauCeti.Subgroup.continuousConstSMul`, for any of their subgroups.
-/

public section

namespace LinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module 𝕜 E] [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [Module 𝕜 F] [ContinuousSMul 𝕜 F]

variable [T2Space F] [FiniteDimensional 𝕜 F]
  {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [Module 𝕜 G] [ContinuousSMul 𝕜 G]

end LinearMap

namespace LinearMap

variable {𝕜 F V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [Module 𝕜 V] [ContinuousSMul 𝕜 V]

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module 𝕜 E] [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E]

/-- In finite dimensions the continuous dual `E →L[𝕜] 𝕜` has the same dimension as `E`: every
linear functional on a finite-dimensional Hausdorff topological vector space is continuous, so
the continuous dual coincides with the algebraic one. -/
theorem dual_finrank_eq : Module.finrank 𝕜 (E →L[𝕜] 𝕜) = Module.finrank 𝕜 E := by
  rw [← LinearEquiv.finrank_eq
    (LinearMap.toContinuousLinearMap : (E →ₗ[𝕜] 𝕜) ≃ₗ[𝕜] E →L[𝕜] 𝕜)]
  exact Subspace.dual_finrank_eq

/-- The matrix in a basis `b` of a continuous endomorphism of a finite-dimensional space, as a
continuous linear map. -/
noncomputable def toMatrixCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι 𝕜 E) : (E →L[𝕜] E) →L[𝕜] Matrix ι ι 𝕜 :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM 𝕜))

/-- The determinant of the matrix of `f` in any basis is the determinant of `f`. -/
theorem det_toMatrixCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι 𝕜 E)
    (f : E →L[𝕜] E) : (toMatrixCLM b f).det = LinearMap.det (f : E →ₗ[𝕜] E) :=
  LinearMap.det_toMatrix b _

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]

end ContinuousLinearMap

namespace Module.Basis

variable {𝕜 F ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [Module 𝕜 F] [ContinuousSMul 𝕜 F] [T2Space F] [FiniteDimensional 𝕜 F]

end Module.Basis

namespace ContinuousLinearMap

variable {R M : Type*} [Semiring R] [IsStablyFiniteRing R] [AddCommMonoid M] [Module R M]
  [TopologicalSpace M] [Module.Free R M] [Module.Finite R M]

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {𝕜 U G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [Module 𝕜 U] [ContinuousSMul 𝕜 U]
  [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [Module 𝕜 G] [ContinuousSMul 𝕜 G] [T2Space G] [FiniteDimensional 𝕜 G]

/-- A continuous linear map into a finite-dimensional Hausdorff topological vector space, from a
topological vector space of the same `finrank`, is invertible exactly when it is injective. The
domain need not be assumed finite-dimensional or Hausdorff: an injective continuous linear map
embeds it into the codomain. -/
theorem isInvertible_iff_injective_of_finrank_eq {A : U →L[𝕜] G}
    (hdim : Module.finrank 𝕜 U = Module.finrank 𝕜 G) : A.IsInvertible ↔ Function.Injective A := by
  refine ⟨IsInvertible.injective, fun hinj ↦ ?_⟩
  have : T2Space U := .of_injective_continuous hinj A.continuous
  have := FiniteDimensional.of_injective (A : U →ₗ[𝕜] G) hinj
  exact ⟨((A : U →ₗ[𝕜] G).linearEquivOfInjective hinj hdim).toContinuousLinearEquiv, by ext; simp⟩

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {𝕜 𝕜' E F : Type*} [DivisionRing 𝕜] [DivisionRing 𝕜']
  [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module 𝕜 F] [Module 𝕜' F]
  [SMulCommClass 𝕜 𝕜' F] [ContinuousConstSMul 𝕜' F] [FiniteDimensional 𝕜' F]

end ContinuousLinearMap

namespace Module.End

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

end Module.End

namespace MultilinearMap

variable {𝕜 ι : Type*} {M : ι → Type*} {N : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [Finite ι] [∀ i, AddCommGroup (M i)] [∀ i, Module 𝕜 (M i)] [∀ i, TopologicalSpace (M i)]
  [∀ i, IsTopologicalAddGroup (M i)] [∀ i, ContinuousSMul 𝕜 (M i)] [∀ i, T2Space (M i)]
  [∀ i, FiniteDimensional 𝕜 (M i)] [AddCommMonoid N] [Module 𝕜 N] [TopologicalSpace N]
  [ContinuousAdd N] [ContinuousSMul 𝕜 N]

/-- A multilinear map on finitely many finite-dimensional Hausdorff topological vector spaces
over a complete nontrivially normed field is continuous when its codomain is an additive
commutative monoid with continuous addition and scalar multiplication. No bound is required. -/
theorem continuous_of_finiteDimensional (f : MultilinearMap (RingHom.id 𝕜) M N) :
    Continuous f :=
  have := fun i ↦ isModuleTopologyOfFiniteDimensional (𝕜 := 𝕜) (E := M i)
  IsModuleTopology.continuous_multilinearMap f

end MultilinearMap

namespace AlternatingMap

variable {𝕜 ι M N : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Finite ι]
  [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousSMul 𝕜 M] [T2Space M] [FiniteDimensional 𝕜 M] [AddCommGroup N] [Module 𝕜 N]
  [TopologicalSpace N] [ContinuousAdd N] [ContinuousSMul 𝕜 N]

/-- On a finite-dimensional Hausdorff topological vector space over a complete nontrivially
normed field, every alternating map is continuous, so alternating maps and continuous alternating
maps form linearly equivalent spaces. -/
def toContinuousAlternatingMap : (M [⋀^ι]→ₗ[𝕜] N) ≃ₗ[𝕜] M [⋀^ι]→L[𝕜] N where
  toFun f := { f with cont := f.toMultilinearMap.continuous_of_finiteDimensional }
  invFun f := f.toAlternatingMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- An alternating map and its continuous version have the same values. -/
@[simp]
theorem coe_toContinuousAlternatingMap (f : M [⋀^ι]→ₗ[𝕜] N) :
    ⇑(toContinuousAlternatingMap f) = f :=
  (rfl)

end AlternatingMap

namespace ContinuousMultilinearMap

variable {R ι N : Type*} {M : ι → Type*} [CommRing R] [IsNoetherianRing R] [Finite ι]
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, TopologicalSpace (M i)]
  [∀ i, Module.Finite R (M i)] [∀ i, Module.Free R (M i)] [AddCommGroup N] [Module R N]
  [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul R N] [Module.Finite R N]
  [Module.Free R N]

/-- The space of continuous multilinear maps between finite free modules over a Noetherian ring
is a finite module. -/
instance instModuleFinite : Module.Finite R (ContinuousMultilinearMap R M N) :=
  .of_injective toMultilinearMapLinear toMultilinearMap_injective

end ContinuousMultilinearMap

namespace ContinuousAlternatingMap

variable {R ι M N : Type*} [CommRing R] [IsNoetherianRing R] [Finite ι] [AddCommGroup M]
  [Module R M] [TopologicalSpace M] [Module.Finite R M] [Module.Free R M] [AddCommGroup N]
  [Module R N] [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul R N]
  [Module.Finite R N] [Module.Free R N]

/-- The space of continuous alternating maps between finite free modules over a Noetherian ring
is a finite module. -/
instance instModuleFinite : Module.Finite R (M [⋀^ι]→L[R] N) :=
  .of_injective (ContinuousMultilinearMap.toMultilinearMapLinear.comp
      (toContinuousMultilinearMapLinear (R := R)))
    (ContinuousMultilinearMap.toMultilinearMap_injective.comp toContinuousMultilinearMap_injective)

end ContinuousAlternatingMap

namespace Seminorm

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]
  [FiniteDimensional 𝕜 E]

end Seminorm

namespace Module.Basis

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]

variable [Fintype ι]

variable [StarRing 𝕜] [ContinuousStar 𝕜]

end Module.Basis

namespace ContinuousLinearMap

variable {R F G H : Type*} [CommSemiring R]
  [AddCommMonoid F] [Module R F] [TopologicalSpace F]
  [AddCommMonoid G] [Module R G] [TopologicalSpace G] [ContinuousAdd G] [ContinuousConstSMul R G]
  [AddCommMonoid H] [Module R H] [TopologicalSpace H] [ContinuousAdd H] [ContinuousConstSMul R H]

end ContinuousLinearMap

section SmulRight

variable {𝕜 E G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [FiniteDimensional 𝕜 E] [T2Space E]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousSMul 𝕜 G]

end SmulRight

namespace Submodule

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  {S D : Submodule 𝕜 E}

/-- A closed subspace of finite codimension and a dense subspace together span the whole space. -/
theorem sup_eq_top_of_dense (hS : IsClosed (S : Set E)) [FiniteDimensional 𝕜 (E ⧸ S)]
    (hD : Dense (D : Set E)) : S ⊔ D = ⊤ := by
  -- The image of `D` in the finite-dimensional Hausdorff quotient `E ⧸ S` is dense and closed.
  have hmap : D.map S.mkQ = ⊤ := by
    rw [← coe_eq_univ, ← (D.map S.mkQ).isClosed_of_finiteDimensional.closure_eq, map_coe]
    exact (S.mkQ_surjective.denseRange.dense_image S.continuous_mkQ hD).closure_eq
  rw [← comap_map_mkQ, hmap, comap_top]

end Submodule

namespace LinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module 𝕜 F]
  [ContinuousSMul 𝕜 F] [T2Space F]

end LinearMap

namespace LinearMap

variable {𝕜 X F G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F] [Module 𝕜 F]
  [ContinuousSMul 𝕜 F] [T2Space F] [FiniteDimensional 𝕜 F]
  [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [Module 𝕜 G]
  [ContinuousSMul 𝕜 G]

/-- **A linear map vanishing on the kernel of a continuous finite-rank map is continuous.** If
`J` is continuous into a finite-dimensional Hausdorff topological vector space and `Λ` vanishes on
the kernel of `J`, then `Λ` factors through the finite-dimensional range of `J`, hence is
continuous. -/
theorem continuous_of_ker_le_ker {J : X →ₗ[𝕜] F} {Λ : X →ₗ[𝕜] G} (hJ : Continuous J)
    (h : ker J ≤ ker Λ) : Continuous Λ := by
  let L : range J →ₗ[𝕜] G := (ker J).liftQ Λ h ∘ₗ J.quotKerEquivRange.symm.toLinearMap
  have hΛ : ⇑Λ = L ∘ J.rangeRestrict := by
    ext x
    have hx : J.quotKerEquivRange.symm (J.rangeRestrict x) = Submodule.Quotient.mk x := by
      rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext (J.quotKerEquivRange_apply_mk x).symm
    simp [L, hx]
  rw [hΛ]
  exact L.continuous_of_finiteDimensional.comp (hJ.subtype_mk _)

end LinearMap

namespace ContinuousAffineMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module 𝕜 E] [ContinuousSMul 𝕜 E] [FiniteDimensional 𝕜 E]
  [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [Module 𝕜 F] [ContinuousSMul 𝕜 F] [T2Space F]

end ContinuousAffineMap
