module

public import ComplexGeometry.Surface.Intersection.Pairing.CurvePairing
public import ComplexGeometry.Algebra.LinearMap.ExceptionalSummand
public import ComplexGeometry.Surface.Exceptional.RationalIntersection

/-!
# The integral homology class of an exceptional curve
-/

@[expose] public noncomputable section

open Module Function Set TauCeti
open scoped Manifold ContDiff

namespace ComplexGeometry

open Singular

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] (h : finrank ℂ E = 2)

open RiemannSphere
open scoped ComplexGeometry.RiemannSphere

variable {i : RiemannSphere → X}

namespace IsEmbeddedRationalCurve

variable (C : IsEmbeddedRationalCurve E i)

theorem selfIntersection_eq_surfacePairing :
    C.selfIntersection h = surfacePairing X h (curveClass C.holomorphic) (curveClass C.holomorphic) :=
  (C.isSmoothHypersurface h).selfIntersection_eq_surfacePairing h C.holomorphic C.embedding
    C.immersion (LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,h]))

theorem exceptional_iff_square :
    IsExceptionalCurveOfFirstKind E i ↔
      surfacePairing X h (curveClass C.holomorphic) (curveClass C.holomorphic) = -1 := by
  rw [C.exceptional_iff h, C.selfIntersection_eq_surfacePairing h]

end IsEmbeddedRationalCurve

theorem isMinimalSurface_iff_square :
    IsMinimalSurface E X ↔ ∀ (i : RiemannSphere → X) (C : IsEmbeddedRationalCurve E i),
      surfacePairing X h (curveClass C.holomorphic) (curveClass C.holomorphic) ≠ -1 := by
  simp_rw [isMinimalSurface_iff_selfIntersection h, IsEmbeddedRationalCurve.selfIntersection_eq_surfacePairing]

namespace IsExceptionalCurveOfFirstKind

attribute [local instance high] Prod.instModule Submodule.module Submodule.Quotient.module

variable (C : IsExceptionalCurveOfFirstKind E i)

theorem square_eq_neg_one :
    surfacePairing X h (curveClass C.holomorphic) (curveClass C.holomorphic) = -1 :=
  (C.toIsEmbeddedRationalCurve.exceptional_iff_square h).mp C

include h in
theorem unimodular_curveClass : IsUnimodular ℤ (curveClass C.holomorphic) :=
  isUnimodular_of_square_neg_one (surfacePairing X h) _ (C.square_eq_neg_one h)

/-- The negative line of the exceptional curve splits over the integers,
including when the surface has torsion in second homology. -/
def homologySplitting :
    (LinearMap.ker (surfacePairing X h (curveClass C.holomorphic)) × ℤ) ≃ₗ[ℤ]
      IntegralHomology X 2 :=
  splitSquareNegOne _ _ (C.square_eq_neg_one h)

theorem homologySplitting_unit :
    C.homologySplitting h (0,1) = curveClass C.holomorphic :=
  splitSquareNegOne_unit _ _ (C.square_eq_neg_one h)

theorem homologySplitting_pairing
    (x y : LinearMap.ker (surfacePairing X h (curveClass C.holomorphic))) (a b : ℤ) :
    surfacePairing X h (C.homologySplitting h (x,a)) (C.homologySplitting h (y,b)) =
      surfacePairing X h x.val y.val - a * b :=
  splitSquareNegOne_pairing _ _ (C.square_eq_neg_one h) (surfacePairing_symmetric h) x y a b

theorem bettiNumber_eq_finrank_orthogonal_add_one :
    bettiNumber X 2 =
      (finrank ℤ (LinearMap.ker (surfacePairing X h (curveClass C.holomorphic))) : ℕ∞) + 1 := by
  let := finite_integralHomology_complex (E := E) (X := X) 2
  let f := surfacePairing X h (curveClass C.holomorphic)
  have hf : Surjective f := by
    intro a
    refine ⟨(-a) • curveClass C.holomorphic, ?_⟩
    rw [map_zsmul, show f (curveClass C.holomorphic) = -1 from C.square_eq_neg_one h]
    simp
  have he := (f.quotKerEquivOfSurjective hf).finrank_eq
  rw [finrank_self] at he
  have hr := (LinearMap.ker f).finrank_quotient_add_finrank
  rw [he] at hr
  rw [bettiNumber_eq_of_equiv_finite X (AddEquiv.refl (IntegralHomology X 2)), ← hr,
    Nat.cast_add, Nat.cast_one, add_comm]

end IsExceptionalCurveOfFirstKind

end ComplexGeometry
