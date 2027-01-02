module

import ComplexGeometry.Sheaf.Comparison.Real.PeriodDifference
import ComplexGeometry.Sheaf.Comparison.Real.TripleDifference
public import ANNS.ChapterII.TransitionEdges
public import ComplexGeometry.Sheaf.Comparison.Real.CechScalar
public import ComplexGeometry.Sheaf.Comparison.Real.RealPeriodImage
public import ComplexGeometry.Sheaf.Comparison.Real.SquareImaginary
import ComplexGeometry.Sheaf.Period.Primitive.FixedCocycle

/-!
# A real primitive for the alternating area of period jumps
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII

open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U : X → Opens X}
  {P : Type} [AddCommGroup P]

/-- For an additive period relation, the square comparison gives a
locally constant real one-cochain. Its coboundary measures the oriented
area of consecutive period jumps, up to one nonzero scalar. -/
theorem HasSquareImaginaryComparison.exists_period_area
    (h : HasSquareImaginaryComparison E X)
    (hu : iSup U = ⊤)
    {w : A (holomorphicAdditiveSheaf E X) U 1} (hw : d (holomorphicAdditiveSheaf E X) U 1 w = 0)
    (hn : holomorphicCechClass hu hw ∉ realPeriodImage E X 1)
    {t : A (GX (TopCat.of X) P) U 1} (ht : d (GX (TopCat.of X) P) U 1 t = 0)
    (φ : P →+ ℂ)
    (hφ : constantHolomorphicClass E X φ 1
      (kappa (GX (TopCat.of X) P) 1 hu (cl t ht)) = 0) :
    ∃ (a : ℝ) (_ : a ≠ 0) (V : X → Opens X) (_ : iSup V = ⊤) (r : X → X)
      (_ : ∀ i, V i ≤ U (r i)) (c : A (GX (TopCat.of X) ℝ) V 1),
      ∀ i j k p, p ∈ V i → p ∈ V j → p ∈ V k →
        Transition.value (X := TopCat.of X) (G := ℝ) c i j p +
        Transition.value (X := TopCat.of X) (G := ℝ) c j k p -
        Transition.value (X := TopCat.of X) (G := ℝ) c i k p = a * ((φ (Transition.value (X := TopCat.of X) (G := P) t (r j) (r k) p) *
            conj (φ (Transition.value (X := TopCat.of X) (G := P) t (r i) (r j) p))).im) := by
  obtain ⟨g,hg,he⟩ := (constantHolomorphicClass_eq_zero_iff_primitive φ hu t ht).mp hφ
  obtain ⟨z,hz,hez⟩ := exists_squareDifference_cochain g hg
    (isLocallyConstant_period_difference t φ g he)
  apply (h U hu z w hz hw).exists_real_triple hu hw hn
    (fun i j k p ↦ (φ (Transition.value (X := TopCat.of X) (G := P) t j k p) *
            conj (φ (Transition.value (X := TopCat.of X) (G := P) t i j p))).im)
  intro W i j k hi hj hk v
  rw [hez W i j hi hj v,hez W j k hj hk v,hez W i k hi hk v,squareDifference_triple,
    he j k v (hj v.property) (hk v.property),he i j v (hi v.property) (hj v.property)]

end ComplexGeometry
