module

public import ComplexGeometry.Curve.Sphere.LineBundle.Dimension
public import ComplexGeometry.Fibration.Evaluation.Ratio.RatioDivisor
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedDegree
public import ComplexGeometry.Fibration.VerticalDivisor.VerticalPlurigenus

/-!
# Plurigenera over the projective line

The fibre data are local. Compactness of the base gives a finite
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
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {t : HolomorphicFunction ℂ RiemannSphere} {b : RiemannSphere}
  [SecondCountableTopology M] (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  {q : RiemannSphere → ℚ} (h : ∀ b, HasFibreRatioAt hp u b (q b))
  {ν : Type*} (A : LineCocycle ℂ RiemannSphere ν)
  (hK : (canonicalLine E M).picardClass = (A.pullback hp).picardClass * L.picardClass)
  {d : ℤ} (hA : A.picardClass = hyperplane.picardClass ^ d)
  (k : ℕ)

include e hconn hK hA in
theorem plurigenus_eq_floor_degree :
    plurigenus E M k =
      ((k : ℤ) * d + degree (floorDivisor ho hpr.isClosedMap hs h k) + 1).toNat := by
  rw [plurigenus_of_vertical e hp ho hs hpr hconn h A hK k,
    finrank_power_tensor_divisor hA]

include e hconn hK hA in
theorem plurigenus_eq_roundedDegree :
    plurigenus E M k =
      (roundedDegree (ratioDivisor ho hpr.isClosedMap hs h) d k + 1).toNat := by
  rw [plurigenus_eq_floor_degree e hp ho hs hpr hconn h A hK hA k]
  rw [roundedDegree_of_eq_floor (ratioDivisor ho hpr.isClosedMap hs h) d k
    (floorDivisor ho hpr.isClosedMap hs h k)]
  intro b
  exact floorDivisor_eq_floor ho hpr.isClosedMap hs h k b

end ComplexGeometry.RiemannSphere
