/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/DifferentialOperator/Elliptic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

import Mathlib.Topology.VectorBundle.FiniteDimensional
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Section

/-!
# Elliptic differential operators between vector bundles

Let `V` and `W` be smooth real vector bundles over a finite-dimensional Hausdorff manifold `M`,
with `V` of finite rank, and let `P : Γ(V) → Γ(W)` be a differential operator of order at most `m`
in Grothendieck's sense (`TauCeti.differentialOperators`). The operator is *elliptic* at a point
`x` (`TauCeti.IsSectionEllipticAt`) if its principal symbol `σ(P)(ξ) : V_x → W_x`
(`TauCeti.sectionPrincipalSymbol`) is bijective at every nonzero covector `ξ ∈ T_x*M`, and
*elliptic* (`TauCeti.IsSectionElliptic`) if it is elliptic at every point. The principal symbol is
taken in the geometric convention; the Fourier principal symbol `σ_F(P) = i ^ m σ_geom(P)` of the
complexified operator is bijective at the same covectors, so the notion does not depend on the
convention. Ellipticity is the hypothesis of the elliptic regularity and Fredholm theory of `P`.

Ellipticity is a condition at the top order only: it is unchanged by adding an operator of lower
order and by multiplying by a nonzero constant, and it is preserved by composition, since principal
symbols multiply (`TauCeti.sectionPrincipalSymbol_comp`). For fibre metrics and a measure positive
on open sets, a formal adjoint of `P` is elliptic exactly when `P` is, since its principal symbol is
`(-1) ^ m` times the fibrewise adjoint of that of `P`
(`LinearMap.IsFormalAdjoint.inner_sectionPrincipalSymbol_apply`).

Over a manifold of positive dimension the cotangent spaces contain nonzero covectors, so an
elliptic operator identifies the fibres `V_x ≅ W_x` through its symbol, and the two bundles have
the same rank. In dimension zero every covector vanishes and every operator is elliptic, whatever
the ranks. Likewise, in positive dimension and over a nonzero fibre, an elliptic operator of order
at most `m + 1` does not have order at most `m`; in particular the zero operator is not elliptic.

Operators of Laplace type (`TauCeti.IsSectionLaplaceType`), such as the rough Laplacian `∇*∇`
(`CovariantDerivative.isSectionLaplaceType_smoothRoughLaplacian`), are elliptic. An operator of
Dirac type (`TauCeti.IsDiracType`) has injective principal symbol at nonzero covectors, so it is
elliptic when its two bundles have the same rank; over a manifold of positive dimension it is
elliptic at an interior point exactly when they do.

## Main definitions

* `TauCeti.IsSectionEllipticAt P x`: the principal symbol of `P` is bijective at every nonzero
  covector at `x`.
* `TauCeti.IsSectionElliptic P`: `P` is elliptic at every point.

## Main results

* `TauCeti.IsSectionEllipticAt.finrank_eq`: in positive dimension, an operator elliptic at an
  interior point is a map between bundles of equal rank.
* `TauCeti.isSectionEllipticAt_of_subsingleton`: in dimension zero every operator is elliptic.
* `TauCeti.IsSectionEllipticAt.notMem_differentialOperators`: in positive dimension, over a nonzero
  fibre, an elliptic operator of order at most `m + 1` does not have order at most `m`.
* `TauCeti.isSectionEllipticAt_add_iff`: ellipticity is unchanged by perturbations of lower order.
* `TauCeti.IsSectionEllipticAt.comp`: the composition of elliptic operators is elliptic.
* `TauCeti.IsSectionEllipticAt.restrictSectionDifferentialOperators`: the restriction of an
  operator elliptic at a point of an open subset is elliptic there.
* `LinearMap.IsFormalAdjoint.isSectionEllipticAt_iff`: a formal adjoint of `P` is elliptic exactly
  when `P` is.
* `TauCeti.IsSectionLaplaceType.isSectionElliptic`: operators of Laplace type are elliptic.
* `TauCeti.IsDiracType.isSectionEllipticAt_iff`: in positive dimension, an operator of Dirac type
  is elliptic exactly when its two bundles have the same rank.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators I*, Ann. of Math. 87 (1968),
  §5 (elliptic symbols and operators).
* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §2 (elliptic differential operators and their symbols).
* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter III,
  §1 (the ellipticity of Dirac operators).
-/

public section

open Bundle
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]
  {m : ℕ} {x : M}

/-- A differential operator `P : Γ(V) → Γ(W)` of order at most `m` between the smooth sections of
two vector bundles is **elliptic at** `x` if, provided `x` is an interior point, its principal
symbol `σ(P)(ξ) : V_x → W_x` (`TauCeti.sectionPrincipalSymbol`) is bijective at every nonzero
covector `ξ ∈ T_x*M`. At a boundary point the condition is empty. -/
def IsSectionEllipticAt
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) (x : M) : Prop :=
  ∀ (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ), ξ ≠ 0 →
    Function.Bijective (sectionPrincipalSymbol I hx P ξ)

/-- A differential operator `P : Γ(V) → Γ(W)` of order at most `m` is **elliptic** if it is
elliptic at every point (`TauCeti.IsSectionEllipticAt`): its principal symbol is bijective at every
nonzero covector at every interior point. -/
def IsSectionElliptic
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m) : Prop :=
  ∀ x, IsSectionEllipticAt P x

variable {P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m}

theorem isSectionElliptic_iff : IsSectionElliptic P ↔ ∀ x, IsSectionEllipticAt P x :=
  Iff.rfl

/-- The principal symbol of an operator elliptic at `x` is bijective at every nonzero covector. -/
theorem IsSectionEllipticAt.sectionPrincipalSymbol_bijective (hP : IsSectionEllipticAt P x)
    (hx : I.IsInteriorPoint x) {ξ : TangentSpace I x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Bijective (sectionPrincipalSymbol I hx P ξ) :=
  hP hx ξ hξ

/-! ### Operations preserving ellipticity -/

section Comp

variable [FiniteDimensional ℝ F'] [ContMDiffVectorBundle ∞ F' W I]
  {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace ℝ F'']
  {U : M → Type*} [TopologicalSpace (TotalSpace F'' U)]
  [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
  [FiberBundle F'' U] [VectorBundle ℝ F'' U] {k : ℕ}

end Comp

section Restrict

variable [FiniteDimensional ℝ F'] [ContMDiffVectorBundle ∞ F' W I] {U : TopologicalSpace.Opens M}

end Restrict

/-! ### Operators of Laplace type -/

/-- **Operators of Laplace type are elliptic**: their principal symbol `-(c ‖ξ‖²) Id` is
invertible at every nonzero covector. -/
theorem IsSectionLaplaceType.isSectionElliptic [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ 2} {c : ℝ}
    (hP : IsSectionLaplaceType P c) : IsSectionElliptic P :=
  fun _ hx _ hξ ↦ hP.sectionPrincipalSymbol_bijective hx hξ

end TauCeti

/-! ### Formal adjoints and operators of Dirac type -/

section Metric

open MeasureTheory TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W]
  {m : ℕ} {x : M}

namespace LinearMap

variable [ContMDiffVectorBundle ∞ F' W I] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle F V] [IsContinuousRiemannianBundle F' W]
  {μ : Measure M} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
  {P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ m}
  {Q : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F', W⟯ Cₛ^∞⟮I; F, V⟯ m}

end LinearMap

namespace TauCeti

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F', W⟯ 1}

end TauCeti

end Metric
