module

import ComplexGeometry.Surface.Fibration.Intersection.PullbackDegreeTest
import ComplexGeometry.Surface.Fibration.Intersection.FiberNumericalClass
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.Fibration.Connected.GeneralFibers
import ComplexGeometry.Surface.AlgebraicDimension.DimensionBounds
import ComplexGeometry.Surface.AlgebraicDimension.VerticalHypersurface
import ComplexGeometry.Surface.Fibration.Intersection.FiberPowers
import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection
import ComplexGeometry.LineBundle.Growth.Characterization
import ComplexGeometry.LineBundle.Picard.TorsionLocalExtension

/-!
# When the curve test on the surface detects degree on the base
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module CurveDivisor

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  {ι : Type*} {L : LineCocycle ℂ B ι}
  {d : finrank ℂ E = 2}
variable [Nontrivial B]

omit [ConnectedSpace M] [Nontrivial B] in
theorem intersectionNumber_pullback_of_degree (b : B) (d : finrank ℂ E = 2)
    (L : LineCocycle ℂ B ι) {μ : Type*} (K : LineCocycle E M μ) :
    (L.pullback hp).intersectionNumber d K =
      L.degree * ((line (point b)).pullback hp).intersectionNumber d K := by
  simp only [intersectionNumber, eulerClass_pullback_of_degree hp b L, map_zsmul,
    LinearMap.smul_apply, zsmul_eq_mul, Int.cast_id]

include hs

theorem intersectionNumber_pullback_zero_of_algebraicDimension_le_one
    (d : finrank ℂ E = 2) (ha : algebraicDimension E M ≤ 1)
    (L : LineCocycle ℂ B ι) {S : Set M} (C : IsAnalyticHypersurface E S) :
    (L.pullback hp).intersectionNumber d C.reducedLine = 0 := by
  have hf := finite_image_hypersurface_of_algebraicDimension_le_one d ha hp hs C
  let := infinite_curve B
  obtain ⟨b,hb⟩ := hf.exists_notMem
  have he : commonZeros (fiberDivisorSection hp b) C.reducedSection = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    exact fun x hx ↦ hb ⟨x,(C.isReduced_reducedSection.eq_zero_iff x).mp hx.2,
      (fiberDivisorSection_zero_iff hp b x).mp hx.1⟩
  obtain ⟨c,hc⟩ := exists_ne b
  obtain ⟨x,rfl⟩ := hs c
  have hd := dense_fiberDivisorSection hp b ⟨x,hc⟩
  rw [intersectionNumber_pullback_of_degree hp b]
  exact mul_eq_zero_of_right _ ((intersectionNumber_eq_zero_iff d hd
    (Set.finite_empty.subset he.subset)).mpr he)

theorem isNefOnCurves_pullback_iff (d : finrank ℂ E = 2) (L : LineCocycle ℂ B ι) :
    (L.pullback hp).IsNefOnCurves d ↔ algebraicDimension E M ≤ 1 ∨ 0 ≤ L.degree := by
  constructor
  · intro h
    have hc : IsCompactComplexSurface E M :=
      ⟨inferInstance,inferInstance,inferInstance,inferInstance,d⟩
    rcases hc.algebraicDimension_cases with ha | ha | ha
    · exact Or.inl (by simp [ha])
    · exact Or.inl ha.le
    exact Or.inr (degree_nonneg_of_nef_pullback hp hs ha h)
  · rintro (ha | hl) S C hi
    · exact (intersectionNumber_pullback_zero_of_algebraicDimension_le_one hp hs d ha L C).ge
    obtain ⟨b⟩ := (inferInstance : Nonempty B)
    rw [intersectionNumber_pullback_of_degree hp b]
    exact mul_nonneg hl (isNefOnCurves_fiber hp hs b d C hi)

end ComplexGeometry.LineCocycle
