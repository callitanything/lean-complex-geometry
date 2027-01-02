module

import ComplexGeometry.Surface.AlgebraicDimension.One.VerticalExceptionalCurve
import ComplexGeometry.LineBundle.Pullback.PullbackConstant
public import ComplexGeometry.Surface.Intersection.Curve.CurveIntersection
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Exceptional.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A base line has degree zero on an exceptional curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open Module LineCocycle

open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B]
  {p : X → B} (f : IsEllipticFibration E p)

theorem degreeOnExceptional_pullback_eq_zero
    (ha : algebraicDimension E X ≤ 1) {i : RiemannSphere → X}
    (C : IsExceptionalCurveOfFirstKind E i)
    {ι : Type*} (A : LineCocycle ℂ B ι) :
    (A.pullback f.holomorphic).degreeOnCurve C.holomorphic = 0 := by
  obtain ⟨z⟩ := (inferInstance : Nonempty RiemannSphere)
  have he : p ∘ i = fun _ ↦ p (i z) :=
    funext fun t ↦ f.eq_of_exceptional_curve ha C (mem_range_self t) (mem_range_self z)
  rw [degreeOnCurve,pullback_comp]
  apply IsTrivial.degree_eq_zero
  exact (show ∀ (q : RiemannSphere → B) (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q),
      q = (fun _ ↦ p (i z)) → (A.pullback hq).IsTrivial from by
    rintro _ _ rfl
    exact A.isTrivial_pullback_const _) _ _ he

end ComplexGeometry.IsEllipticFibration
