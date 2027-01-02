module

public import ComplexGeometry.Surface.Intersection.Curve.CurveIntersection
import ComplexGeometry.Divisor.Multiplicity.OrderPullback
import ComplexGeometry.LineBundle.Picard.Pullback
import ComplexGeometry.LineBundle.Tensor.Local

/-!
# Degree under a change of parameter

It suffices to check the pullback on the lines of individual points.
This applies to positive and negative divisor coefficients.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B C : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]

namespace LineCocycle

open CurveDivisor

theorem IsPointSection.pullback_equiv {ι : Type*} {L : LineCocycle ℂ C ι}
    {s : L.sections} {c : C} (h : IsPointSection s c)
    (p : B ≃ₘ^∞⟮𝓘(ℂ),𝓘(ℂ)⟯ C) :
    IsPointSection (L.pullbackSections p.contMDiff s) (p.symm c) := by
  constructor
  · have hr := ramificationIndexAt_eq_one_of_leftInverse
      (p.contMDiff (p.symm c)) (p.symm.contMDiff _) (Eventually.of_forall p.symm_apply_apply)
    rw [vanishingOrder_pullbackSections,hr,p.apply_symm_apply,h.simple,mul_one]
  · intro b hb
    exact h.away _ (fun he ↦ hb (p.eq_symm_apply.mpr he))

variable [T2Space B] [CompactSpace B] [ConnectedSpace B]
  [T2Space C] [CompactSpace C] [ConnectedSpace C]
  {ι : Type*} (L : LineCocycle ℂ C ι)

theorem degree_pullback_of_degree_point {p : B → C}
    (hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ p) {n : ℤ}
    (h : ∀ c, ((line (point c)).pullback hp).degree = n) :
    (L.pullback hp).degree = L.degree * n := by
  obtain ⟨D,hD⟩ := L.exists_divisor
  have h₁ := degree_eq_of_picardClass hD
  have h₂ := degree_eq_of_picardClass ((PicardGroup.pullback_picardClass hp _).symm.trans
    ((congrArg (PicardGroup.pullback hp) hD).trans (PicardGroup.pullback_picardClass hp _)))
  rw [← h₁,← h₂,LineCocycle.degree_divisor]
  clear hD h₁ h₂
  have step (A : Function.locallyFinsupp C ℤ) (c : C) :
      ((line (A + point c)).pullback hp).degree = ((line A).pullback hp).degree + n := by
    rw [← h c,← degree_tensor,← pullback_tensor]
    exact degree_eq_of_picardClass ((tensorIso _ _).pullback hp).picardClass_eq.symm
  induction D using CurveDivisor.induction_on with
  | zero =>
    have hz : (line (0 : Function.locallyFinsupp C ℤ)).picardClass = 1 := (toPicard C).map_one
    have hpz : ((line (0 : Function.locallyFinsupp C ℤ)).pullback hp).picardClass = 1 := by
      rw [← PicardGroup.pullback_picardClass,hz,map_one]
    rw [map_zero,zero_mul]
    exact ((picardClass_eq_one_iff _).mp hpz).degree_eq_zero
  | add A c ih =>
    rw [step,ih,map_add,degree_point,add_mul,one_mul]
  | sub A c ih =>
    have ha := step (A - point c) c
    rw [sub_add_cancel,ih] at ha
    rw [map_sub,degree_point,sub_mul,one_mul,ha,add_sub_cancel_right]

theorem degree_pullback_equiv (p : B ≃ₘ^∞⟮𝓘(ℂ),𝓘(ℂ)⟯ C) :
    (L.pullback p.contMDiff).degree = L.degree := by
  simpa using L.degree_pullback_of_degree_point p.contMDiff
    (n := 1) (fun c ↦ ((isPointSection c).pullback_equiv p).degree_eq_one)

theorem degreeOnCurve_comp_equiv {E M κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] (A : LineCocycle E M κ)
    {i : C → M} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (p : B ≃ₘ^∞⟮𝓘(ℂ),𝓘(ℂ)⟯ C) :
    A.degreeOnCurve (hi.comp p.contMDiff) = A.degreeOnCurve hi := by
  rw [degreeOnCurve,← A.pullback_comp hi p.contMDiff]
  exact degree_pullback_equiv _ p

end LineCocycle

end ComplexGeometry
