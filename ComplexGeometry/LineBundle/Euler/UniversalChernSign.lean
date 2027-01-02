module

import ComplexGeometry.Curve.Degree.CurveChernEuler
import ComplexGeometry.LineBundle.Chern.Simultaneous
import ComplexGeometry.Curve.Sphere.LineBundle.Picard
public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
public import ComplexGeometry.LineBundle.Chern.Difference
import ComplexGeometry.Curve.Euler.CurveEulerDegree

/-!
# Calibration by the hyperplane line on the Riemann sphere
-/

public section

open CategoryTheory TauCeti TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

open Singular

namespace RiemannSphere

theorem chernDifference_hyperplane {m : ℤ} (h : hyperplane.chernDifference m = 0) :
    m = -1 := by
  let ev := (complexHomologicalOrientation RiemannSphere).evalFundamentalClass
    Complex.finrank_real_complex integerCoefficients.{0} (ContinuousMap.id RiemannSphere)
  have he : (ev hyperplane.eulerClass).down = 1 :=
    hyperplane.eulerNumber_eq_degree.trans degree_hyperplane
  rw [LineCocycle.chernDifference, sub_eq_zero, hyperplane.firstChernLift_eq_neg_eulerClass] at h
  have ht := congrArg ev h
  rw [map_neg, map_zsmul] at ht
  have h' : -(ev hyperplane.eulerClass).down = m • (ev hyperplane.eulerClass).down :=
    congrArg ULift.down ht
  simpa [he, zsmul_eq_mul] using h'.symm

end RiemannSphere

open scoped RiemannSphere

namespace LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M]
  [ConnectedSpace M] [LocallyCompactSpace M] [SecondCountableTopology M]
  (L : LineCocycle E M ι)

/-- The first Chern class of the exponential sequence is the negative of the Euler class, on a
connected, locally compact, second-countable Hausdorff complex manifold of any dimension. The
equality is in integral cohomology and includes torsion. The coefficient is forced by a line of
degree one on the second factor of a product. Paracompactness follows from the topological
assumptions. -/
theorem firstChernLift_eq_neg_eulerClass_of_connected :
    integralEvaluationEquiv M 2 L.firstChernLift = -L.eulerClass := by
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ RiemannSphere
  obtain ⟨m, hL, hP⟩ := L.exists_common_chernDifference RiemannSphere.hyperplane
  rw [chernDifference, sub_eq_zero, RiemannSphere.chernDifference_hyperplane hP, neg_one_zsmul] at hL
  exact hL

end LineCocycle

end ComplexGeometry
