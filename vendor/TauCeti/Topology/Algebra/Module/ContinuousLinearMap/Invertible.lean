/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/Module/ContinuousLinearMap/Invertible.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.Topology.Algebra.Module.Equiv.SMul
import Mathlib.Tactic.Abel

/-!
# Invertibility of continuous linear maps: persistence, products, and completeness

The totalized inverse of a continuous linear map is zero when the map is not invertible.
Consequently, convergence of inverse maps to any nonzero map forces eventual invertibility.
The inverse of an invertible map also suffices, including on trivial spaces. These results apply
without completeness or continuity of the original family, and are useful when differentiating
inverse families. The difference of two inverses satisfies the resolvent identity, which
controls variation of inverse operators by variation of the original operators.

Over a semifield, multiplying a map by a nonzero scalar `c` preserves invertibility, and the inverse
of `c • f` is `c⁻¹ • f.inverse`, also for `c` from a subfield of the scalars; this is how the
inverse of a positively homogeneous family of maps is seen to be homogeneous of the opposite
degree. For such a nonzero scalar `c` with `c - A` invertible, `1 - A / c` is a unit
(`ContinuousLinearMap.isUnit_one_add_neg_inv_smul`). Scaling the identity by a nonzero scalar `c`
from a group with zero acting on the space, such as complex multiplication on `ℂ` viewed as a
real-linear map, is invertible (`ContinuousLinearMap.isUnit_smul_id_of_ne_zero`). On a
topological division semiring, `a ↦ a • c` is invertible exactly when `c ≠ 0`
(`ContinuousLinearMap.isInvertible_toSpanSingleton_iff`).

A one-sided inverse of an invertible map is its inverse
(`ContinuousLinearMap.IsInvertible.eq_inverse_of_comp_eq_id_left` and `_right`). A composite
`g ∘L f` with `g` injective is invertible exactly when both factors are
(`ContinuousLinearMap.isInvertible_comp_iff_of_injective_left`), without any dimension or
completeness assumption; this is how invertibility of a derivative of a composite passes to
the factors.

An endomorphism is invertible exactly when it is a unit of the endomorphism ring
(`ContinuousLinearMap.isInvertible_iff_isUnit`), and two invertible maps determine a transition
unit (`ContinuousLinearMap.IsInvertible.transitionUnit`). A map is invertible exactly when its
negation is (`ContinuousLinearMap.isInvertible_neg_iff`), so a difference `f - g` is invertible
exactly when `g - f` is (`ContinuousLinearMap.isInvertible_sub_comm`).

The identity map is invertible (`ContinuousLinearMap.isInvertible_id`), and so is a map agreeing
pointwise with an equality cast (`ContinuousLinearMap.isInvertible_of_eq_cast`), including zero
modules.

The file also records that the product `f.prodMap g` of two continuous linear maps is invertible
exactly when both factors are, which is how block-diagonal second derivatives on a product space
are shown to be invertible. More generally, a map `M₁ × M₂ → M₁ × M₃` which preserves the first
coordinate is block lower triangular, and it is invertible exactly when its diagonal block
`M₂ → M₃` is. This is the shape of the differential of a fibre-preserving map between vector
bundles over the same base, read in bundle charts. Symmetrically, a map `M₁ × M₂ → M₃ × M₂` which
preserves the second coordinate is invertible exactly when its diagonal block `M₁ → M₃` is
(`ContinuousLinearMap.isInvertible_iff_of_snd_comp_eq`). Two invertible maps on `M₁ × M₂` which
agree on `M₁` have mutually inverse diagonal blocks `M₂ → M₂`
(`ContinuousLinearMap.IsInvertible.snd_comp_inverse_comp_inr_comp_snd_comp_inverse_comp_inr`).
Pairing a map with the zero map into a one-point module does not change its invertibility
(`ContinuousLinearMap.isInvertible_zero_prod_iff`).
For a continuous linear map `B : M → N`, the map `(u, l) ↦ (B u + l, u)` from `M × N` to `N × M`
is invertible
(`ContinuousLinearMap.isInvertible_coprod_id_prod_fst`).

Between uniformly topologized modules an invertible continuous linear map transfers
completeness from the codomain to the domain, because its inverse is a uniform homeomorphism.

An invertible map restricts to an invertible map between submodules `p` and `q` as soon as its
inverse maps `q` into `p` (`ContinuousLinearMap.IsInvertible.restrictOfTower`), and the inverse of
the restriction is the restriction of the inverse
(`ContinuousLinearMap.IsInvertible.coe_inverse_restrictOfTower_apply`). The same holds for a map
`f` defined only on a larger submodule `P ⊇ p`, composed with the inclusion of `p` and corestricted
to `q` (`ContinuousLinearMap.IsInvertible.codRestrictOfTower_comp`,
`ContinuousLinearMap.IsInvertible.coe_inverse_codRestrictOfTower_comp_apply`).

The rectangular Jacobson identity says that `1 - u ∘ v` and `1 - v ∘ u` are invertible together,
even for maps between different modules. It transports invertibility from an operator to its
extension through a continuous linear retract, without any choice of complementary submodule.
-/

public section

open Filter
open scoped Topology

namespace ContinuousLinearMap

section IsUnit

variable {R M : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M] [Module R M]

/-- An endomorphism is invertible, that is, a continuous linear equivalence, exactly when it is a
unit of the ring of continuous endomorphisms. -/
theorem isInvertible_iff_isUnit {f : M →L[R] M} : f.IsInvertible ↔ IsUnit f :=
  ⟨fun ⟨e, he⟩ ↦ he ▸ ((ContinuousLinearEquiv.unitsEquiv R M).symm e).isUnit,
    fun ⟨u, hu⟩ ↦ ⟨ContinuousLinearEquiv.unitsEquiv R M u, hu ▸ rfl⟩⟩

end IsUnit

section TransitionUnit

variable {R E F : Type*} [Semiring R]
  [TopologicalSpace E] [AddCommMonoid E] [Module R E]
  [TopologicalSpace F] [AddCommMonoid F] [Module R F]

end TransitionUnit

section Sub

variable {R E F : Type*} [Ring R]
  [TopologicalSpace E] [AddCommGroup E] [Module R E] [IsTopologicalAddGroup E]
  [TopologicalSpace F] [AddCommGroup F] [Module R F] [IsTopologicalAddGroup F]

/-- The difference of two inverse operators is obtained by composing their difference
in reverse order with their inverses (the resolvent identity). -/
theorem IsInvertible.inverse_sub_inverse {f g : E →L[R] F}
    (hf : f.IsInvertible) (hg : g.IsInvertible) :
    f.inverse - g.inverse = f.inverse ∘L (g - f) ∘L g.inverse := by
  ext v
  simp [hf.inverse_apply_self, hg.self_apply_inverse]

end Sub

section Neg

variable {R E F : Type*} [Ring R] [TopologicalSpace E] [AddCommGroup E] [Module R E]
  [TopologicalSpace F] [AddCommGroup F] [Module R F] [IsTopologicalAddGroup F]

end Neg

section Restrict

variable {R S M N : Type*} [Semiring R] [Semiring S] [SMul R S]
  [TopologicalSpace M] [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]
  [TopologicalSpace N] [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]

variable {X : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module R X] [Module S X]
  [IsScalarTower R S X]

end Restrict

section OneSided

variable {R M M₂ : Type*} [Semiring R]
  [TopologicalSpace M] [AddCommMonoid M] [Module R M]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂]
  {f : M →L[R] M₂} {g : M₂ →L[R] M}

end OneSided

section Comp

variable {R M₁ M₂ M₃ : Type*} [Semiring R]
  [TopologicalSpace M₁] [AddCommMonoid M₁] [Module R M₁]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂]
  [TopologicalSpace M₃] [AddCommMonoid M₃] [Module R M₃]

end Comp

section CompleteSpace

variable {R E F : Type*} [Semiring R]
  [UniformSpace E] [AddCommGroup E] [IsUniformAddGroup E] [Module R E]
  [UniformSpace F] [AddCommGroup F] [IsUniformAddGroup F] [Module R F]

/-- The domain of an invertible continuous linear map between uniformly topologized modules is
complete when the codomain is: its inverse is a uniform homeomorphism. -/
theorem completeSpace_of_isInvertible [CompleteSpace F] {f : E →L[R] F} (hf : f.IsInvertible) :
    CompleteSpace E := by
  obtain ⟨e, _⟩ := hf
  exact (e.isUniformEmbedding.completeSpace_congr e.surjective).mpr inferInstance

end CompleteSpace

variable {𝕜 E F ι : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSMul 𝕜 F]

/-- If the inverses of a family converge to a nonzero map, then the family is eventually
invertible. Convergence uses the topology of bounded convergence; neither completeness nor
convergence of the original family is required. -/
theorem eventually_isInvertible_of_tendsto_inverse {A : ι → E →L[𝕜] F} {B : F →L[𝕜] E}
    {l : Filter ι} (h : Tendsto (fun i => (A i).inverse) l (𝓝 B)) (hB : B ≠ 0) :
    ∀ᶠ i in l, (A i).IsInvertible := by
  filter_upwards [h.eventually_ne hB] with i hi
  by_contra hA
  exact hi (inverse_of_not_isInvertible hA)

/-- If the inverses of a family converge to the inverse of an invertible map, then the family
is eventually invertible. Convergence uses the topology of bounded convergence; neither
completeness nor convergence of the original family is required. -/
theorem IsInvertible.eventually_of_tendsto_inverse {A : ι → E →L[𝕜] F} {B : E →L[𝕜] F}
    (hB : B.IsInvertible) {l : Filter ι}
    (h : Tendsto (fun i => (A i).inverse) l (𝓝 B.inverse)) :
    ∀ᶠ i in l, (A i).IsInvertible := by
  by_cases hzero : B.inverse = 0
  · -- Then the zero map `F → E` is invertible, so both spaces are trivial.
    obtain ⟨hF, hE⟩ := isInvertible_zero_iff.mp (hzero ▸ hB.inverse)
    exact Eventually.of_forall fun i ↦
      Subsingleton.elim 0 (A i) ▸ isInvertible_zero_iff.mpr ⟨hE, hF⟩
  · exact eventually_isInvertible_of_tendsto_inverse h hzero

section Smul

variable {𝕜 M M₂ : Type*} [Semifield 𝕜]
  [TopologicalSpace M] [AddCommMonoid M] [Module 𝕜 M] [ContinuousConstSMul 𝕜 M]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module 𝕜 M₂] [ContinuousConstSMul 𝕜 M₂]

omit [ContinuousConstSMul 𝕜 M] in
/-- Multiplying a continuous linear map by a nonzero scalar does not change its
invertibility. -/
@[simp]
theorem isInvertible_smul_iff {c : 𝕜} (hc : c ≠ 0) {f : M →L[𝕜] M₂} :
    (c • f).IsInvertible ↔ f.IsInvertible := by
  rw [smul_eq_smulLeft_comp hc, isInvertible_equiv_comp]

/-- The inverse of `c • f` is `c⁻¹ • f.inverse`. This holds for every scalar: both sides vanish
when `c = 0` or when `f` is not invertible. -/
theorem inverse_smul (c : 𝕜) (f : M →L[𝕜] M₂) : (c • f).inverse = c⁻¹ • f.inverse := by
  rcases eq_or_ne c 0 with rfl | hc
  · -- `zero_smul` is unavailable here: `M →L[𝕜] M₂` is a `𝕜`-module only under
    -- `ContinuousAdd M₂`, which these lemmas do not assume.
    have h0 : (0 : 𝕜) • f = 0 := by ext; simp
    ext y
    simp [h0]
  rw [smul_eq_smulLeft_comp hc, inverse_equiv_comp]
  ext y
  rw [comp_apply, ContinuousLinearEquiv.coe_coe,
    (ContinuousLinearEquiv.symm_apply_eq _ (y := c⁻¹ • y)).2 (by simp [smul_smul, hc]),
    map_smul, smul_apply]

/-- The inverse of `c • f` is `c⁻¹ • f.inverse` also for a scalar `c` from a subfield `S` of the
scalars of `f`, such as a real multiple of a complex-linear map. -/
theorem inverse_smul_of_isScalarTower {S : Type*} [Semifield S] [Algebra S 𝕜]
    [Module S M] [IsScalarTower S 𝕜 M] [ContinuousConstSMul S M]
    [Module S M₂] [IsScalarTower S 𝕜 M₂] [ContinuousConstSMul S M₂]
    (c : S) (f : M →L[𝕜] M₂) : (c • f).inverse = c⁻¹ • f.inverse := by
  have h (d : S) (g : M₂ →L[𝕜] M) : d • g = algebraMap S 𝕜 d • g := by
    ext; simp [algebraMap_smul]
  rw [show c • f = algebraMap S 𝕜 c • f by ext; simp [algebraMap_smul], inverse_smul, h,
    map_inv₀]

end Smul

section OneAddNegInvSMul

variable {𝕜 S M : Type*} [Field 𝕜] [Field S] [Algebra S 𝕜]
  [TopologicalSpace M] [AddCommGroup M] [Module 𝕜 M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul 𝕜 M] [Module S (M →L[𝕜] M)] [IsScalarTower S 𝕜 (M →L[𝕜] M)]

end OneAddNegInvSMul

section SMulId

variable {R S M : Type*} [Semiring R] [GroupWithZero S] [TopologicalSpace M] [AddCommMonoid M]
  [Module R M] [DistribMulAction S M] [SMulCommClass R S M] [ContinuousConstSMul S M]

end SMulId

section ToSpanSingleton

variable {𝕜 : Type*} [DivisionSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousMul 𝕜]

end ToSpanSingleton

section SMulIdSemifield

variable {𝕜 : Type*} [Semifield 𝕜] [TopologicalSpace 𝕜] [ContinuousMul 𝕜]

end SMulIdSemifield

section ProdMap

variable {R M₁ M₂ M₃ M₄ : Type*} [Semiring R]
  [TopologicalSpace M₁] [AddCommMonoid M₁] [Module R M₁]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂]
  [TopologicalSpace M₃] [AddCommMonoid M₃] [Module R M₃]
  [TopologicalSpace M₄] [AddCommMonoid M₄] [Module R M₄]

end ProdMap

section FstPreserving

variable {R M₁ M₂ M₃ : Type*} [Semiring R]
  [TopologicalSpace M₁] [AddCommGroup M₁] [Module R M₁]
  [TopologicalSpace M₂] [AddCommGroup M₂] [Module R M₂]
  [TopologicalSpace M₃] [AddCommGroup M₃] [Module R M₃] [IsTopologicalAddGroup M₃]

end FstPreserving

section CoprodId

variable {R M N : Type*} [Ring R] [TopologicalSpace M] [AddCommGroup M] [Module R M]
  [TopologicalSpace N] [AddCommGroup N] [Module R N] [IsTopologicalAddGroup N]

end CoprodId

section OneSubComp

variable {R M N : Type*} [Ring R]
  [TopologicalSpace M] [AddCommGroup M] [Module R M] [IsTopologicalAddGroup M]
  [TopologicalSpace N] [AddCommGroup N] [Module R N] [IsTopologicalAddGroup N]

end OneSubComp

end ContinuousLinearMap
