module

public import ComplexGeometry.Curve.Degree.CurveEulerChar
public import ComplexGeometry.Divisor.Hypersurface.Cohomology
public import ComplexGeometry.Surface.Blowup.Numerical.AdjunctionTransform
public import ComplexGeometry.Surface.Adjunction.DivisorRiemannRoch

/-!
# Smooth connected curves preserve the Riemann–Roch formula under twisting
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} {ι κ τ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] (h : finrank ℂ E = 2)
  (L : LineCocycle E X ι) (K : LineCocycle E X κ)

namespace LineCocycle.IsDefiningSection

variable {L} {s : L.sections}
  {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] {i : B → X}
  (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (he : Topology.IsEmbedding i)
  (hd : ∀ b, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b))
  (hs : IsDefiningSection s (range i))

include h hi he hd hs

omit [CompactSpace X] in
theorem arithmeticGenus_eq_curveGenus : arithmeticGenus s = (curveGenus B : ℤ) := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,h])
  have hc : Topology.IsClosedEmbedding i := ⟨he,(isCompact_range hi.continuous).isClosed⟩
  rw [hs.arithmeticGenus_eq_one_sub hi e hc hd, structureEulerChar_curve]
  ring

theorem moduleEulerChar_eq_intersectionNumber :
    moduleEulerChar (divisorModule s K) =
      K.intersectionNumber h L + 1 - curveGenus B := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,h])
  have hc : Topology.IsClosedEmbedding i := ⟨he,(isCompact_range hi.continuous).isClosed⟩
  rw [hs.moduleEulerChar_divisorModule_eq K hi e hc hd, holomorphicEulerChar_curve,
    intersectionNumber_eq_degreeOnCurve h K hi he hd hs,degreeOnCurve]

theorem mem_riemannRochSubgroup :
    L.picardClass ∈ PicardGroup.riemannRochSubgroup h := by
  apply (L.mem_riemannRochSubgroup_iff h).mpr
  intro A
  have h₁ := L.riemannRochDifference_sub_homLine h A
  have h₂ := hs.adjunction_genus h hi he hd
  have h₃ := hs.moduleEulerChar_eq_intersectionNumber h A hi he hd
  rw [moduleEulerChar_divisorModule A hs.dense_ne_zero] at h₃
  omega

end LineCocycle.IsDefiningSection

end ComplexGeometry
