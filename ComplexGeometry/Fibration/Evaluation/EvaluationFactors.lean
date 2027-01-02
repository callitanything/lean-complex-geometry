module

import ComplexGeometry.Fibration.Evaluation.EvaluationRemainder
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Floor.FloorRemainder
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLine
import ComplexGeometry.Fibration.Evaluation.Power.DirectImage
import ComplexGeometry.LineBundle.Picard.Pullback

/-!
# Splitting a trivial power using the direct image

If a power of the original line is trivial, its rounded line and the
remaining line are both trivial. This also holds over a noncompact curve.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory CurveDivisor Opposite

variable {E ι : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {L : LineCocycle E M ι} [T1Space B]
  (ho : IsOpenMap p) (hs : Surjective p) (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  {κ : Type*} {A : LineCocycle ℂ B κ}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf)
  {Q : Function.locallyFinsupp B ℚ} (h : ∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (Q b))

include hconn in
theorem isTrivial_power_iff_factors (k : ℕ) :
    (L.power k).IsTrivial ↔
      (roundedLine A Q k).IsTrivial ∧
        (floorRemainderLine ho hpr.isClosedMap hs h k).IsTrivial := by
  constructor
  · intro ht
    obtain ⟨ψ⟩ := ((L.power k).isTrivial_iff_iso).mp ht
    let qiso : ((trivial ℂ B).pullback hp).Iso (trivial E M) := isoOfFactorEq _ _ (by
      intro x
      filter_upwards [] with y
      rfl)
    let P := roundedLine A Q k
    let I : P.moduleSheaf ≅ (trivial ℂ B).moduleSheaf :=
      evaluationPowerImageIso hp ho hs hpr hconn φ h k ≪≫
        (holomorphicPushforward hp).mapIso (ψ.symm.trans qiso.symm).moduleIso ≪≫
        ((trivial ℂ B).curvePullbackDirectImageIso hp ho hs hpr hconn).symm
    let θ : P.Iso (trivial ℂ B) := (isoEquivModuleIso P (trivial ℂ B)).symm I
    have hP : P.IsTrivial := P.isTrivial_iff_iso.mpr ⟨θ.symm⟩
    refine ⟨hP, ?_⟩
    apply (picardClass_eq_one_iff _).mp
    have hL := (picardClass_eq_one_iff _).mpr ht
    have hfact := power_picardClass_eq_pullback_mul_remainder hp ho hpr.isClosedMap hs φ h k
    have hP' : (P.pullback hp).picardClass = 1 := by
      rw [← PicardGroup.pullback_picardClass hp, (picardClass_eq_one_iff _).mpr hP, map_one]
    rw [hP', one_mul] at hfact
    exact hfact.symm.trans hL
  · rintro ⟨hP, hR⟩
    apply (picardClass_eq_one_iff _).mp
    rw [power_picardClass_eq_pullback_mul_remainder hp ho hpr.isClosedMap hs φ h k]
    have hP' : ((roundedLine A Q k).pullback hp).picardClass = 1 := by
      rw [← PicardGroup.pullback_picardClass hp, (picardClass_eq_one_iff _).mpr hP, map_one]
    rw [hP', (picardClass_eq_one_iff _).mpr hR, one_mul]

end ComplexGeometry.LineCocycle
