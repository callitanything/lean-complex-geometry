module

import ComplexGeometry.Surface.Fibration.Intersection.HorizontalDegree
import ComplexGeometry.Surface.Intersection.GenusOneComponent
import ComplexGeometry.Curve.Map.Genus
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import ComplexGeometry.Surface.Normalization.CompactNormalization
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Fibration.Intersection.FiberPowers
import ComplexGeometry.Surface.Fibration.Intersection.HorizontalComponent

/-!
# A horizontal elliptic component and its multiplicity
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CurveDivisor

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2} {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
  [IsManifold 𝓘(ℂ) ∞ C] [T2Space C] [CompactSpace C] [ConnectedSpace C] [Nontrivial C]
  {p : X → C} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : C)
  {ι : Type} {L : LineCocycle E X ι} {t : L.sections}

/-- A moving test fiber gives a horizontal component. The two orthogonality
conditions make it smooth and elliptic even without any smoothness of the map. -/
theorem exists_horizontal_elliptic_component (hg : 1 ≤ curveGenus C)
    (hf : 0 < ((line (point b)).pullback hp).intersectionNumber d L)
    (hn : (canonicalLine E X).IsNefOnCurves d)
    (hl : (canonicalLine E X).intersectionNumber d L = 0)
    (ho : ∀ R : LineCocycle E X X, (canonicalLine E X).intersectionNumber d R = 0 →
      L.intersectionNumber d R = 0) (ht : t ≠ 0) :
    ∃ (S : Set X) (D : IsAnalyticHypersurface E S) (Y : CompactNormalization E S),
      Surjective (p ∘ Y.map) ∧
      0 < ((line (point b)).pullback hp).intersectionNumber d D.reducedLine ∧
      (canonicalLine E X).intersectionNumber d D.reducedLine = 0 ∧
      D.reducedLine.intersectionNumber d D.reducedLine = 0 ∧ curveGenus Y.Source = 1 ∧
      IsSmoothHypersurface ℂ E S ∧
      ∃ k : ℕ, 0 < k ∧
        (k : ℤ) ≤ ((line (point b)).pullback hp).intersectionNumber d L ∧
        (L.pullback Y.holomorphic).picardClass = (D.reducedLine.pullback Y.holomorphic).picardClass ^ k := by
  let A := IsCompactDivisor.of_dense (L.dense_nonzero ht)
  obtain ⟨i, hi⟩ := A.exists_horizontal_component hp b d hf.ne'
  let D := A.component i
  let Y := A.normalization i d
  have hr := D.isReduced_reducedSection
  have hz : ∀ x ∈ i.val, t.val x = 0 := fun _ hx ↦ IsCompactDivisor.component_zero i hx
  have hk := hr.intersection_zero_of_component hn ht hz hl
  have hp' := hr.intersection_pos_of_horizontal hp b d Y hi
  have hc := hg.trans (curveGenus_le_of_surjective (hp.comp Y.holomorphic) hi)
  refine ⟨i.val, D, Y, hi, hp', hk, ?_⟩
  exact hr.genus_one_of_zero_intersections Y hc
    (isNefOnCurves_fiber hp (Surjective.of_comp hi) b d) hp' ht hz hk (ho _ hk)

end ComplexGeometry
