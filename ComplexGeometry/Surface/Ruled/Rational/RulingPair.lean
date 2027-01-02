module

import ComplexGeometry.Surface.Ruled.Rational.FiberNumbers
import ComplexGeometry.Curve.RiemannRoch.SectionBounds
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.Fibration.Intersection.FiberPowers
import ComplexGeometry.Surface.Ruled.Rational.IsotropicPair

/-!
# A twisted pair and a free pencil for a ruling of genus zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CurveDivisor

open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B] {p : X → B}

omit [FiniteDimensional ℂ E] [CompactSpace X] [ConnectedSpace X] [T2Space X]
    [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem exists_fiber_pair_of_genus_zero (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
    (hg : curveGenus B = 0) (b : B) :
    ∃ w : ((line (point b)).pullback hp).sections,
      ∀ x, (fiberDivisorSection hp b).val x ≠ 0 ∨ w.val x ≠ 0 := by
  obtain ⟨c,hc⟩ := exists_ne b
  have he : (line (point c)).picardClass = (line (point b)).picardClass :=
    (picardClass_eq_iff_degree_eq_of_genus_zero hg).mpr
      ((isPointSection c).degree_eq_one.trans (isPointSection b).degree_eq_one.symm)
  obtain ⟨e⟩ := (picardClass_eq_iff _ _).mp he
  refine ⟨(e.pullback hp).sectionsEquiv (fiberDivisorSection hp c),fun x ↦ ?_⟩
  rw [Iso.sectionsEquiv_apply]
  by_cases hx : p x = b
  · exact .inr (mul_ne_zero ((e.pullback hp).ne_zero _)
      (fun hz ↦ hc (((fiberDivisorSection_zero_iff hp c x).mp hz).symm.trans hx)))
  exact .inl (fun hz ↦ hx ((fiberDivisorSection_zero_iff hp b x).mp hz))

/-- The comparison concerns lines on the original surface only. No
splitting theorem for vector bundles on the base is needed. -/
theorem IsHolomorphicFiberBundle.exists_twisted_pair_of_genus_zero
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 2) (hg : curveGenus B = 0)
    (hne : ¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) :
    ∃ (F : LineCocycle E X B) (v w : F.sections),
      (∀ x, v.val x ≠ 0 ∨ w.val x ≠ 0) ∧ F.intersectionNumber d F = 0 ∧
      ∃ (A : LineCocycle E X X) (s : A.sections) (t : (F.tensor A).sections),
        F.intersectionNumber d A = 1 ∧ Dense {x | s.val x ≠ 0} ∧
        Dense {x | t.val x ≠ 0} ∧ (commonZeros s t).Finite := by
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  obtain ⟨w,hw⟩ := exists_fiber_pair_of_genus_zero h.1 hg b
  obtain ⟨hr,hi,hf,hk⟩ := h.sphere_fiber_numbers d b
  exact ⟨_,fiberDivisorSection h.1 b,w,hw,hf,
    hr.exists_twisted_pair_of_isotropic hi (isNefOnCurves_fiber h.1 h.2.1 b d) ha hf hk hne⟩

end ComplexGeometry
