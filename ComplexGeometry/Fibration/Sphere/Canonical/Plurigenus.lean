module

public import ComplexGeometry.Curve.Sphere.LineBundle.Dimension
public import ComplexGeometry.Fibration.Evaluation.Ratio.RatioDivisor
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedDegree
public import ComplexGeometry.Fibration.VerticalDivisor.VerticalPlurigenus
public import ComplexGeometry.Curve.Divisor.DivisorDegree
public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
public import ComplexGeometry.Fibration.Evaluation.Ratio.RationalDegree
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init
public import ComplexGeometry.Analysis.Hypersurface.Path.CodimensionTwo
public import ComplexGeometry.Curve.Divisor.Section.DivisorSections
public import ComplexGeometry.Fibration.Adjunction.FiberJacobian
public import ComplexGeometry.Fibration.VerticalDivisor.VerticalDirectImage
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import TauCeti.Analysis.Complex.Hartogs

/-!
# Plurigenera over the projective line

The fiber data are local. Compactness of the base gives a finite
support on which the rounded degree is calculated.
-/

public section

open CategoryTheory Opposite Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open CurveDivisor LineCocycle
open scoped Classical

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {p : M → RiemannSphere}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {t : HolomorphicFunction ℂ RiemannSphere} {b : RiemannSphere}
  (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  {q : RiemannSphere → ℚ} (h : ∀ b, HasFiberRatioAt hp u b (q b))
  {ν : Type*} (A : LineCocycle ℂ RiemannSphere ν)
  (hK : (canonicalLine E M).picardClass = (A.pullback hp).picardClass * L.picardClass)
  {d : ℤ} (hA : A.picardClass = hyperplane.picardClass ^ d)
  (k : ℕ)

include hconn hK hA in
theorem plurigenus_eq_floor_degree :
    plurigenus E M k =
      ((k : ℤ) * d + degree (floorDivisor ho hpr.isClosedMap hs h k) + 1).toNat := by
  rw [plurigenus_of_vertical hp ho hs hpr hconn h A hK k,
    finrank_power_tensor_divisor hA]

include hconn hK hA in
theorem plurigenus_eq_roundedDegree :
    plurigenus E M k =
      (roundedDegree (ratioDivisor ho hpr.isClosedMap hs h) d k + 1).toNat := by
  rw [plurigenus_eq_floor_degree hp ho hs hpr hconn h A hK hA k]
  rw [roundedDegree_of_eq_floor (ratioDivisor ho hpr.isClosedMap hs h) d k
    (floorDivisor ho hpr.isClosedMap hs h k)]
  intro b
  exact floorDivisor_eq_floor ho hpr.isClosedMap hs h k b

end ComplexGeometry.RiemannSphere
