module

public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedFiberOrder
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLine
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatio
public import ComplexGeometry.Fibration.VerticalDivisor.VerticalTwistSections
public import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
public import ComplexGeometry.LineBundle.Tensor.Evaluation
public import ComplexGeometry.LineBundle.Tensor.Power
public import ComplexGeometry.Fibration.Evaluation.EvaluationPlurigenus

/-!
# Direct images of the powers of a line from its evaluation divisor

One module isomorphism and one rational divisor determine every
nonnegative power. The line upstairs need not be canonical.
-/

@[expose] public noncomputable section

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

def evaluationPowerImageIso :
    (roundedLine A Q k).moduleSheaf ≅ (holomorphicPushforward hp).obj (L.power k).moduleSheaf :=
  verticalTwistDirectImageIso hp ho hs hpr hconn
    (roundedDivisor_nonneg_of_fiberRatio h k)
    (hasVerticalOrderAt_roundedDivisor h k ho hpr.isClosedMap hs) (A.power k) ≪≫
    (holomorphicPushforward hp).mapIso (((A.pullback hp).tensorHomIso L).ofTensorPower k).moduleIso

def evaluationPowerEquiv :
    (roundedLine A Q k).sections ≃ₗ[ℂ] (L.power k).sections :=
  (verticalTwistEquiv hp ho hs hpr hconn
    (roundedDivisor_nonneg_of_fiberRatio h k)
    (hasVerticalOrderAt_roundedDivisor h k ho hpr.isClosedMap hs) (A.power k)).trans
    (((A.pullback hp).tensorHomIso L).ofTensorPower k).sectionsEquivComplex

theorem evaluationPowerEquiv_apply (f : (roundedLine A Q k).sections)
    {x : M} (hx : roundedDivisor Q k (p x) = 0) :
    (evaluationPowerEquiv hp ho hs hpr hconn φ h k f).val x =
      f.val (p x) * (evaluationHom hp φ.hom).val x ^ k := by
  change (((A.pullback hp).tensorHomIso L).ofTensorPower k).hom.val x *
    (verticalTwistEquiv hp ho hs hpr hconn
      (roundedDivisor_nonneg_of_fiberRatio h k)
      (hasVerticalOrderAt_roundedDivisor h k ho hpr.isClosedMap hs) (A.power k) f).val x = _
  rw [Iso.ofTensorPower_apply, tensorHomIso_apply, one_zpow, one_mul]
  exact verticalTwistEquiv_apply _ _ _ _ _ _ _ _ f hx

theorem evaluationPowerImageIso_hom_toOpen (U : Opens B) (f : (roundedLine A Q k).sections) :
    (show (L.power k).sectionsOn (fiberTube hp.continuous U) from
      (evaluationPowerImageIso hp ho hs hpr hconn φ h k).hom.val.app (op U)
        ((roundedLine A Q k).toOpen U f)) =
      (L.power k).toOpen (fiberTube hp.continuous U)
        (evaluationPowerEquiv hp ho hs hpr hconn φ h k f) := by
  change (((A.pullback hp).tensorHomIso L).ofTensorPower k).hom.moduleMap.val.app
    (op (fiberTube hp.continuous U))
    ((verticalTwistDirectImageIso hp ho hs hpr hconn
      (roundedDivisor_nonneg_of_fiberRatio h k)
      (hasVerticalOrderAt_roundedDivisor h k ho hpr.isClosedMap hs) (A.power k)).hom.val.app (op U)
        ((roundedLine A Q k).toOpen U f)) = _
  have hh := verticalTwistDirectImageIso_hom_app hp ho hs hpr hconn
    (roundedDivisor_nonneg_of_fiberRatio h k)
    (hasVerticalOrderAt_roundedDivisor h k ho hpr.isClosedMap hs) (A.power k) U
    ((roundedLine A Q k).toOpen U f)
  apply Subtype.ext
  funext x
  have hhx := congrFun (congrArg Subtype.val hh) x
  change (((A.pullback hp).tensorHomIso L).ofTensorPower k).hom.val x.val *
    (show ((A.power k).pullback hp |>.tensor ((A.pullback hp).homLine L |>.power k)).sectionsOn
        (fiberTube hp.continuous U) from
      (verticalTwistDirectImageIso hp ho hs hpr hconn
        (roundedDivisor_nonneg_of_fiberRatio h k)
        (hasVerticalOrderAt_roundedDivisor h k ho hpr.isClosedMap hs) (A.power k)).hom.val.app (op U)
        ((roundedLine A Q k).toOpen U f)).val x = _
  rw [hhx]
  rfl

include ho hs hpr hconn φ h in
theorem finrank_power_of_evaluation :
    Module.finrank ℂ (L.power k).sections = Module.finrank ℂ (roundedLine A Q k).sections := by
  exact (evaluationPowerEquiv hp ho hs hpr hconn φ h k).finrank_eq.symm

end ComplexGeometry.LineCocycle
