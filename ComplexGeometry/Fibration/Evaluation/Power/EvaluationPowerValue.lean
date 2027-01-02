module

public import ComplexGeometry.Fibration.Evaluation.Floor.FloorRemainder
public import ComplexGeometry.Fibration.Evaluation.Power.DirectImage
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedFiberOrder
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedImage

/-!
# Evaluating a power after removing its full fibers

The value in preferred frames agrees everywhere with the remaining
section, including on the fibers where the rounding divisor is positive.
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
  (k : ℕ)

theorem evaluationHom_power_apply (x : M) :
    (evaluationHom hp (evaluationPowerImageIso hp ho hs hpr hconn φ h k).hom).val x =
      (floorRemainder ho hpr.isClosedMap hs h k).val x := by
  have hQ : ratioDivisor ho hpr.isClosedMap hs h = Q := by
    ext b
    exact ratioDivisor_apply ho hpr.isClosedMap hs h b
  have hD : floorDivisor ho hpr.isClosedMap hs h k = roundedDivisor Q k := by
    rw [floorDivisor_eq_roundedDivisor hp ho hs h k hpr.isClosedMap, hQ]
  let P := roundedLine A Q k
  let U := P.domain (P.indexAt (p x))
  let f := P.localFrame (le_refl U)
  let z : fiberTube hp.continuous U := ⟨x, P.mem_domain (p x)⟩
  have hh := verticalTwistDirectImageIso_hom_app hp ho hs hpr hconn
    (roundedDivisor_nonneg_of_fiberRatio h k)
    (hasVerticalOrderAt_roundedDivisor h k ho hpr.isClosedMap hs) (A.power k) U f
  have hhx := congrFun (congrArg Subtype.val hh) z
  change (((A.pullback hp).tensorHomIso L).ofTensorPower k).hom.val x *
    (show ((A.power k).pullback hp |>.tensor ((A.pullback hp).homLine L |>.power k)).sectionsOn
      (fiberTube hp.continuous U) from
        (verticalTwistDirectImageIso hp ho hs hpr hconn
          (roundedDivisor_nonneg_of_fiberRatio h k)
          (hasVerticalOrderAt_roundedDivisor h k ho hpr.isClosedMap hs) (A.power k)).hom.val.app (op U) f).val z = _
  rw [Iso.ofTensorPower_apply, tensorHomIso_apply, one_zpow, one_mul, hhx]
  rw [Hom.mapOn_apply]
  change (verticalTwistMap hp ho (roundedDivisor_nonneg_of_fiberRatio h k)
    (hasVerticalOrderAt_roundedDivisor h k ho hpr.isClosedMap hs) (A.power k)).val x *
      f.val ⟨p x, P.mem_domain (p x)⟩ = _
  rw [localFrame_apply]
  change (verticalTwistMap hp ho (roundedDivisor_nonneg_of_fiberRatio h k)
    (hasVerticalOrderAt_roundedDivisor h k ho hpr.isClosedMap hs) (A.power k)).val x *
      P.factor (P.indexAt (p x)) (P.indexAt (p x)) (p x) = _
  rw [P.self _ _ (P.mem_domain (p x)), mul_one]
  change (verticalMap hp ho (roundedDivisor_nonneg_of_fiberRatio h k)
    (hasVerticalOrderAt_roundedDivisor h k ho hpr.isClosedMap hs)).val x =
      (verticalMap hp ho (floorDivisor_nonneg ho hpr.isClosedMap hs h k)
        (hasVerticalOrderAt_floorDivisor ho hpr.isClosedMap hs h k)).val x
  have hcompat (D D' : Function.locallyFinsupp B ℤ) (hD0 : 0 ≤ D) (hD'0 : 0 ≤ D')
      (v : ∀ b, HasVerticalOrderAt hp
        (((A.pullback hp).homLine L).powSection (evaluationHom hp φ.hom) k) b (D b).toNat)
      (v' : ∀ b, HasVerticalOrderAt hp
        (((A.pullback hp).homLine L).powSection (evaluationHom hp φ.hom) k) b (D' b).toNat)
      (he : D = D') : (verticalMap hp ho hD0 v).val x = (verticalMap hp ho hD'0 v').val x := by
    cases he
    rfl
  exact hcompat _ _ _ _ _ _ hD.symm

end ComplexGeometry.LineCocycle
