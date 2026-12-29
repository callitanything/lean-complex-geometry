/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/Module/LinearPMap/Resolvent/Compact.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace
import TauCeti.Analysis.Normed.Operator.Compact.RieszTheory
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Partial linear maps with compact resolvent

A partial linear map `A : X →ₗ.[𝕜] X` has *compact resolvent* when its resolvent
`R(lambda) = (lambda • I - A)⁻¹` is a compact operator at some point `lambda` of its resolvent
set. By the resolvent identity `R(mu) = R(lambda) - (mu - lambda) R(lambda) R(mu)` and the ideal
property of compact operators, the resolvent is then compact at every point of the resolvent
set. So the choice of the point is immaterial, and compactness can be tested at any convenient
one, such as `lambda = i` for a self-adjoint operator.

The inverse `(A - lambda)⁻¹` of the opposite shift is the resolvent of `-A` at `-lambda`, and
`R(-lambda, -A) = -R(lambda, A)` (`LinearPMap.resolvent_neg`). Hence `-A` has compact resolvent
exactly when `A` does, and the convention `(A - lambda)⁻¹` defines the same class of operators as
`(lambda - A)⁻¹`.

An operator with compact resolvent has discrete spectrum made of eigenvalues of finite
multiplicity; for self-adjoint operators on a Hilbert space the converse also holds (Reed–Simon
XIII.64). Examples include Dirac and Laplace-type operators on closed manifolds and the Dirac
operators of spectral triples. In particular the kernel of an operator with compact resolvent is
finite-dimensional: the resolvent `R(lambda)` acts on it as multiplication by `lambda⁻¹`. Its
range is closed, being the range of the compact perturbation `1 - lambda R(lambda)` of the identity.

## Main definitions

* `LinearPMap.HasCompactResolvent`: some resolvent of `A` is a compact operator.

## Main results

* `LinearPMap.isCompactOperator_resolvent_of_isCompactOperator_resolvent`: compactness of one
  resolvent gives compactness of every resolvent.
* `LinearPMap.hasCompactResolvent_iff_isCompactOperator_resolvent`: compact resolvent can be
  tested at any single point of the resolvent set.
* `LinearPMap.hasCompactResolvent_neg_iff`: `-A` has compact resolvent exactly when `A` does.
* `LinearPMap.hasCompactResolvent_conj_iff`: conjugation by a continuous linear equivalence
  preserves compact resolvent.
* `LinearPMap.HasCompactResolvent.finiteDimensional_ker`: an operator with compact resolvent has a
  finite-dimensional kernel.
* `LinearPMap.HasCompactResolvent.isClosed_range`: an operator with compact resolvent on a normed
  space has closed range.
* `LinearPMap.finiteDimensional_of_hasCompactResolvent_toPMap_top`: a bounded linear operator
  defined on the entire space has compact resolvent only in finite dimensions.
* `LinearPMap.HasCompactResolvent.countable_spectrum`: on a Banach space, an operator with compact
  resolvent has countable spectrum. A point `w` of the spectrum of `A` is `z - μ⁻¹` for the point
  `μ = (z - w)⁻¹` of the spectrum of the compact operator `R(z)`
  (`TauCeti.LinearPMap.notMem_spectrum_resolvent_iff`), whose spectrum is countable
  (`IsCompactOperator.countable_spectrum`).

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Chapter III, §6.8.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  §XIII.14.
-/

public section

noncomputable section

namespace LinearPMap

/-! ## Compact resolvents -/

section Definition

variable {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
variable {A : X →ₗ.[𝕜] X} {lambda : 𝕜}

variable (A) in
/-- A partial linear map `A` has **compact resolvent** if its resolvent
`R(lambda) = (lambda • I - A)⁻¹` is a compact operator at some point `lambda` of its resolvent
set. It is then compact at every point of the resolvent set
(`LinearPMap.HasCompactResolvent.isCompactOperator_resolvent`). -/
def HasCompactResolvent : Prop :=
  ∃ lambda ∈ A.continuousResolventSet, IsCompactOperator (A.resolvent lambda)

/-- A compact resolvent at a single resolvent point gives a compact resolvent. -/
theorem HasCompactResolvent.of_isCompactOperator_resolvent (hl : lambda ∈ A.continuousResolventSet)
    (hc : IsCompactOperator (A.resolvent lambda)) : A.HasCompactResolvent :=
  ⟨lambda, hl, hc⟩

end Definition

section Compact

variable {𝕜 X : Type*} [CommRing 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
  [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X]
variable {A : X →ₗ.[𝕜] X} {lambda mu : 𝕜}

end Compact

section ClosedRange

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {A : X →ₗ.[𝕜] X}

/-- **An operator with compact resolvent has closed range**, on a normed space. -/
theorem HasCompactResolvent.isClosed_range (h : A.HasCompactResolvent) :
    _root_.IsClosed (LinearMap.range A.toFun : Set X) := by
  -- At a point `lambda` of the resolvent set, the range of `A` is the range of the compact
  -- perturbation `1 - lambda R(lambda)` of the identity, which is closed: for `x` in the domain,
  -- `A x = (1 - lambda R(lambda)) (A x - lambda x)`, and
  -- `(1 - lambda R(lambda)) z = A (-R(lambda) z)`.
  obtain ⟨lambda, hl, hc⟩ := h
  have hK : IsCompactOperator (lambda • A.resolvent lambda) := by
    rw [FunLike.coe_smul]
    exact hc.smul lambda
  convert hK.isClosed_range_one_sub using 1
  ext y
  simp only [SetLike.mem_coe, LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨A x - lambda • (x : X), ?_⟩
    have hx : A.resolvent lambda (A x - lambda • (x : X)) = -(x : X) := by
      rw [← neg_sub, _root_.map_neg, resolvent_smul_sub_apply hl]
    simp [hx]
  · rintro ⟨z, rfl⟩
    refine ⟨-⟨_, resolvent_mem_domain hl z⟩, ?_⟩
    rw [toFun_eq_coe, map_neg, apply_resolvent hl, neg_sub]
    simp

end ClosedRange

section Neg

variable {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
  [IsTopologicalAddGroup X] {A : X →ₗ.[𝕜] X}

end Neg

section Conj

variable {𝕜 E F : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {A : E →ₗ.[𝕜] E}

end Conj

section FiniteDimensional

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup X]
  [TopologicalSpace X] [Module 𝕜 X] [T2Space X] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]
  {A : X →ₗ.[𝕜] X}

/-- **An operator with compact resolvent has a finite-dimensional kernel.** At a point `lambda` of
the resolvent set, `R(lambda)` acts on the kernel as multiplication by `lambda⁻¹`, and the
eigenspaces of a compact operator at nonzero scalars are finite-dimensional. If `0` is a resolvent
point, the kernel is trivial. -/
theorem HasCompactResolvent.finiteDimensional_ker (h : A.HasCompactResolvent) :
    FiniteDimensional 𝕜 A.ker := by
  obtain ⟨lambda, hl, hc⟩ := h
  rcases eq_or_ne lambda 0 with rfl | hne
  · have hker : A.ker = ⊥ := ker_eq_bot'.2 fun x hx ↦
      eq_zero_of_apply_eq_smul hl x (by rw [hx, zero_smul])
    rw [hker]
    infer_instance
  · have := hc.finiteDimensional_eigenspace (inv_ne_zero hne)
    refine Submodule.finiteDimensional_of_le
      (S₂ := Module.End.eigenspace (A.resolvent lambda : X →ₗ[𝕜] X) lambda⁻¹) fun x hx ↦ ?_
    obtain ⟨y, rfl, hy⟩ := mem_ker_iff.1 hx
    have hR := resolvent_apply_of_apply_eq_smul hl y (c := 0) (by rw [hy, zero_smul])
    rw [sub_zero] at hR
    exact Module.End.mem_eigenspace_iff.2 hR

end FiniteDimensional

section Spectrum

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] {A : E →ₗ.[𝕜] E}

end Spectrum

end LinearPMap
