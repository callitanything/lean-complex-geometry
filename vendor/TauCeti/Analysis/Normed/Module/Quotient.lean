/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Normed/Module/Quotient.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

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
