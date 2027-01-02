module

import ComplexGeometry.Sheaf.Module.Curve.CurveHigherVanishing
public import ComplexGeometry.Curve.RiemannRoch.Basic
import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
import ComplexGeometry.LineBundle.Section.Identity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import ComplexGeometry.Curve.Sphere.Basic

/-!
# Euler characteristics on compact curves

The curve lies in `Type` as in the definitions of sheaf cohomology and `curveGenus`.
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [CompactSpace B] [T2Space B]

namespace LineCocycle

variable {ι κ : Type*} (L : LineCocycle ℂ B ι) (K : LineCocycle ℂ B κ)

theorem subsingleton_cohomology_curve (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (L.cohomology q) :=
  L.isCoherent.subsingleton_cohomology_curve q hq

theorem holomorphicEulerChar_eq_index01 :
    L.holomorphicEulerChar = L.index01 :=
  L.isCoherent.moduleEulerChar_eq_index01_curve

variable [ConnectedSpace B]

theorem holomorphicEulerChar_curve :
    L.holomorphicEulerChar = L.degree + 1 - curveGenus B :=
  L.holomorphicEulerChar_eq_index01.trans L.index01_eq_degree

theorem moduleEulerChar_divisorModule_curve {s : L.sections} (hs : s ≠ 0) :
    moduleEulerChar (divisorModule s K) = L.degree := by
  rw [moduleEulerChar_divisorModule K (L.dense_nonzero hs), holomorphicEulerChar_curve,
    holomorphicEulerChar_curve, degree_homLine]
  ring

end LineCocycle

/-- On a compact connected Hausdorff complex curve, the Euler characteristic of the
structure sheaf is one minus the genus. -/
theorem structureEulerChar_curve (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ) ∞ B] [CompactSpace B] [T2Space B] [ConnectedSpace B] :
    structureEulerChar ℂ B = 1 - (curveGenus B : ℤ) :=
  (LineCocycle.trivial ℂ B).holomorphicEulerChar_eq_index01.trans LineCocycle.index01_trivial

end ComplexGeometry
