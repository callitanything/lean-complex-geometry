module

import ComplexGeometry.Fibration.Stein.Factorization
import ComplexGeometry.Surface.AlgebraicDimension.One.FiberGenus
import ComplexGeometry.Surface.AlgebraicDimension.One.FibrationComparison
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The connected factor of any pencil in algebraic dimension one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  (d : finrank ℂ E = 2) (ha : algebraicDimension E X ≤ 1)

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {p : X → B}

include d ha in
theorem isEllipticFibration_of_algebraicDimension_le_one
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hc : ∀ b, IsConnected (p ⁻¹' {b})) :
    IsEllipticFibration E p := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
  exact ⟨hp,hp.continuous.isProperMap,inferInstance,hc,d,
    fun b ↦ genus_regularFiber_eq_one_of_algebraicDimension_le_one hp b ha hc e⟩

omit [CompactSpace B] in
omit [ConnectedSpace B] in
include d ha in
/-- Every holomorphic surjection onto a smooth connected curve factors as
an elliptic fibration followed by a finite holomorphic surjection. -/
theorem exists_elliptic_factor_of_algebraicDimension_le_one
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C) (_ : IsManifold 𝓘(ℂ) ∞ C)
      (_ : T2Space C) (_ : CompactSpace C) (_ : ConnectedSpace C) (_ : Nontrivial C)
      (q : X → C) (r : C → B), IsEllipticFibration E q ∧
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ r ∧ r ∘ q = p ∧ Surjective r ∧ IsProperMap r ∧
      ∀ b, (r ⁻¹' {b}).Finite := by
  obtain ⟨C,t,c,m,hT,hC,hn,q,r,hq,hr,he,hsq,hsr,_,hpr,hc,hfin,_⟩ :=
    exists_stein_factorization_curve hp hp.continuous.isProperMap hs
  let hK : CompactSpace C := hsq.compactSpace hq.continuous
  exact ⟨C,t,c,m,hT,hK,hC,hn,q,r,isEllipticFibration_of_algebraicDimension_le_one d ha hq hc,
    hr,he,hsr,hpr,hfin⟩

variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [T2Space C] [CompactSpace C] [ConnectedSpace C] {q : X → C}

omit [T2Space X] in
include ha in
theorem IsEllipticFibration.existsUnique_equiv (h : IsEllipticFibration E p)
    (h' : IsEllipticFibration E q) :
    ∃! φ : B ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ C, ∀ x, φ (p x) = q x :=
  existsUnique_curve_equiv_of_algebraicDimension_le_one h.holomorphic ha h'.holomorphic
    h.dimension h.connected h'.connected

end ComplexGeometry
