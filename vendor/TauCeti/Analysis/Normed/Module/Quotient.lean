/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Module/Quotient.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Normed.Operator.NormedAddGroupHom
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.SeparationQuotient.Basic
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.SmoothingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Category.TopCommRingCat

/-!
# Norm estimates on quotient modules

Descending a continuous semilinear map through a submodule contained in its kernel preserves its
operator norm, so the map is bounded by its operator norm times the quotient norm. Equivalently,
precomposition with the quotient projection preserves operator norms. These facts apply to
seminormed spaces and arbitrary submodules, and supply the metric part of the duality between a
quotient and the annihilator of its defining submodule.
Likewise, descending a bounded semilinear map to `SeparationQuotient E` via
`SeparationQuotient.liftCLM` preserves its operator norm (`SeparationQuotient.norm_liftCLM`).
The quotient projection is moreover a normed quotient map on the underlying seminormed additive
groups (`Submodule.isQuotient_toNormedAddGroupHom_mkQL`) and a metric surjection
(`Submodule.isMetricSurjection_mkQL`). For isometric scalar homomorphisms, metric surjections are
exactly the maps whose `toNormedAddGroupHom` is a normed quotient map
(`ContinuousLinearMap.isMetricSurjection_iff_isQuotient`); precomposition with these maps preserves
the operator norm (`ContinuousLinearMap.opNorm_comp_of_isQuotient`). Postcomposing a map
with the quotient projection by a larger submodule does not increase its operator norm
(`Submodule.norm_mkQL_comp_le_of_le`). A closed-subspace
quotient has a chosen bounded nonlinear right inverse with public bound constant two
(`Submodule.quotientRightInverse`, `Submodule.quotientRightInverse_nnnorm`).

The quotient module also inherits a contractive action of a possibly noncommutative
seminormed ring. In particular, this applies to quotients of a normed ring by left ideals.
Over such a ring, every linear map out of a quotient of a finite free module with the maximum
norm is bounded for the quotient norm (`LinearMap.exists_bound_of_pi_quotient`), by descending
the coordinate bound `LinearMap.norm_pi_apply_le_sum`. The submodule need not be closed.

The estimates reuse Mathlib's quotient norm and quotient lift for bounded additive homomorphisms.
-/

public section

open scoped NNReal

namespace Submodule

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
  {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]

/-- Descending through a quotient does not increase the operator norm. -/
theorem norm_liftQL_le (S : Submodule 𝕜 E) (f : E →SL[σ] F) (h : S ≤ f.ker) :
    ‖S.liftQL f h‖ ≤ ‖f‖ := by
  let g := f.toLinearMap.toAddMonoidHom.mkNormedAddGroupHom ‖f‖ f.le_opNorm
  have hg : ∀ x ∈ S.toAddSubgroup, g x = 0 := fun x hx ↦ h hx
  have hnorm := f.norm_eq_normedAddGroupHom g (fun _ ↦ rfl)
  calc
    ‖S.liftQL f h‖ = ‖NormedAddGroupHom.lift S.toAddSubgroup g hg‖ := by
      apply ContinuousLinearMap.norm_eq_normedAddGroupHom
      intro x
      obtain ⟨x, rfl⟩ := S.mkQ_surjective x
      -- Both quotient lifts evaluate to the original map on representatives.
      rfl
    _ ≤ ‖g‖ := NormedAddGroupHom.norm_lift_le _ _ _
    _ = ‖f‖ := hnorm.symm

/-- Precomposition with the quotient projection preserves the operator norm. -/
@[simp]
theorem norm_comp_mkQL (S : Submodule 𝕜 E) (f : E ⧸ S →SL[σ] F) :
    ‖f.comp S.mkQL‖ = ‖f‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
    intro x
    exact (f.le_opNorm (S.mkQ x)).trans
      (mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le S x) (norm_nonneg f))
  · have h : S ≤ (f.comp S.mkQL).ker := by
      intro x hx
      simp [(Submodule.Quotient.mk_eq_zero S).mpr hx]
    have heq : S.liftQL (f.comp S.mkQL) h = f := by
      ext x
      obtain ⟨x, rfl⟩ := S.mkQ_surjective x
      simp
    simpa only [heq] using S.norm_liftQL_le (f.comp S.mkQL) h

/-- Descending through a quotient preserves the operator norm. -/
@[simp]
theorem norm_liftQL (S : Submodule 𝕜 E) (f : E →SL[σ] F) (h : S ≤ f.ker) :
    ‖S.liftQL f h‖ = ‖f‖ := by
  have heq : (S.liftQL f h).comp S.mkQL = f := by ext x; simp
  rw [← S.norm_comp_mkQL (S.liftQL f h), heq]

end Submodule

namespace ContinuousLinearMap

variable {𝕜 𝕜₂ 𝕜₃ E F G : Type*}
  [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂] [NontriviallyNormedField 𝕜₃]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜₂ F] [NormedSpace 𝕜₃ G]
  {σ₁₂ : 𝕜 →+* 𝕜₂} {σ₂₃ : 𝕜₂ →+* 𝕜₃} {σ₁₃ : 𝕜 →+* 𝕜₃}

variable [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃] [RingHomIsometric σ₁₂]

end ContinuousLinearMap

namespace Submodule

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

end Submodule

namespace SeparationQuotient

variable {𝕜 𝕜₂ E F : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂]
  {σ₁₂ : 𝕜 →+* 𝕜₂} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]

end SeparationQuotient

namespace Submodule.Quotient

variable {R E : Type*} [SeminormedRing R] [SeminormedAddCommGroup E]
  [Module R E] [IsBoundedSMul R E]

/-- The quotient action of a seminormed ring is contractive whenever the original action is.
The ring need not be commutative, and the submodule need not be closed. -/
instance isBoundedSMul (S : Submodule R E) : IsBoundedSMul R (E ⧸ S) :=
  .of_norm_smul_le fun r x => by
    have hbound (y : E) :
        ‖r • (Submodule.Quotient.mk y : E ⧸ S)‖ ≤ ‖r‖ * ‖y‖ :=
      (norm_mk_le S (r • y)).trans (norm_smul_le r y)
    by_cases hr : ‖r‖ = 0
    · obtain ⟨y, rfl⟩ := S.mkQ_surjective x
      simpa only [Submodule.mkQ_apply, hr, zero_mul] using hbound y
    · have hrpos : 0 < ‖r‖ := lt_of_le_of_ne (norm_nonneg r) (Ne.symm hr)
      apply (div_le_iff₀' hrpos).mp
      apply QuotientAddGroup.le_norm_iff.mpr
      intro y hy
      exact (div_le_iff₀' hrpos).mpr (hy ▸ hbound y)

end Submodule.Quotient

namespace LinearMap

variable {R M ι : Type*} [SeminormedRing R] [SeminormedAddCommGroup M]
  [Module R M] [IsBoundedSMul R M] [Fintype ι]

end LinearMap

public section

namespace Submodule

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The quotient norm gives a right inverse of bound `2` for a closed-subspace quotient. -/
noncomputable def quotientRightInverse (W : Submodule 𝕜 F) [IsClosed (W : Set F)] :
    W.mkQL.NonlinearRightInverse := by
  classical
  have h (z : F ⧸ W) : ∃ x : F, W.mkQL x = z ∧ ‖x‖ ≤ 2 * ‖z‖ := by
    by_cases hz : z = 0
    · exact ⟨0, by simp [hz]⟩
    · obtain ⟨x, hx, hxn⟩ := Submodule.Quotient.norm_mk_lt z (norm_pos_iff.2 hz)
      exact ⟨x, hx, by linarith⟩
  choose lift hlift using h
  exact ⟨lift, 2, fun z ↦ (hlift z).2, fun z ↦ (hlift z).1⟩

/-- The chosen quotient lift has the public uniform bound constant two. -/
@[simp]
theorem quotientRightInverse_nnnorm (W : Submodule 𝕜 F) [IsClosed (W : Set F)] :
    W.quotientRightInverse.nnNorm = 2 := by
  simp only [quotientRightInverse]

end Submodule
