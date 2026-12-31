module

public import ComplexGeometry.Fibration.VerticalDivisor.VerticalPlurigenus
public import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
public import ComplexGeometry.LineBundle.Tensor.Power

/-!
# Direct image of a power of the canonical line

Here the chosen isomorphism with the canonical line fixes the comparison,
including its action in the preferred frames away from the floor divisor.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {t : HolomorphicFunction ℂ B} {b : B}
  [SecondCountableTopology M] (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  [T1Space B] {q : B → ℚ} (h : ∀ b, HasFiberRatioAt hp u b (q b))
  {ν : Type*} (A : LineCocycle ℂ B ν)
  (φ : ((A.pullback hp).tensor L).Iso (canonicalLine E M))
  (k : ℕ)

def verticalCanonicalImageIso :
    ((A.power k).tensor (CurveDivisor.line (floorDivisor ho hpr.isClosedMap hs h k))).moduleSheaf ≅
      (holomorphicPushforward hp).obj ((canonicalLine E M).power k).moduleSheaf :=
  verticalTwistDirectImageIso e hp ho hs hpr hconn
    (floorDivisor_nonneg ho hpr.isClosedMap hs h k)
    (hasVerticalOrderAt_floorDivisor ho hpr.isClosedMap hs h k) (A.power k) ≪≫
    (holomorphicPushforward hp).mapIso (φ.ofTensorPower k).moduleIso

def verticalCanonicalEquiv :
    ((A.power k).tensor (CurveDivisor.line (floorDivisor ho hpr.isClosedMap hs h k))).sections ≃ₗ[ℂ]
      canonicalPower E M (k : ℤ) :=
  (verticalTwistEquiv e hp ho hs hpr hconn
    (floorDivisor_nonneg ho hpr.isClosedMap hs h k)
    (hasVerticalOrderAt_floorDivisor ho hpr.isClosedMap hs h k) (A.power k)).trans
      (φ.ofTensorPower k).sectionsEquivComplex

theorem verticalCanonicalEquiv_apply
    (f : ((A.power k).tensor (CurveDivisor.line (floorDivisor ho hpr.isClosedMap hs h k))).sections)
    {x : M} (hx : floorDivisor ho hpr.isClosedMap hs h k (p x) = 0) :
    (verticalCanonicalEquiv e hp ho hs hpr hconn h A φ k f).val x =
      φ.hom.val x ^ k * (f.val (p x) * u.val x ^ k) := by
  change (φ.ofTensorPower k).hom.val x *
    (verticalTwistEquiv e hp ho hs hpr hconn
      (floorDivisor_nonneg ho hpr.isClosedMap hs h k)
      (hasVerticalOrderAt_floorDivisor ho hpr.isClosedMap hs h k) (A.power k) f).val x = _
  rw [φ.ofTensorPower_apply, verticalTwistEquiv_apply _ _ _ _ _ _ _ _ _ f hx]
  rfl

theorem verticalCanonicalImageIso_hom_toOpen (U : Opens B)
    (f : ((A.power k).tensor (CurveDivisor.line (floorDivisor ho hpr.isClosedMap hs h k))).sections) :
    (show ((canonicalLine E M).power k).sectionsOn (fiberTube hp.continuous U) from
      (verticalCanonicalImageIso e hp ho hs hpr hconn h A φ k).hom.val.app (op U)
        (((A.power k).tensor (CurveDivisor.line (floorDivisor ho hpr.isClosedMap hs h k))).toOpen U f)) =
      ((canonicalLine E M).power k).toOpen (fiberTube hp.continuous U)
        (verticalCanonicalEquiv e hp ho hs hpr hconn h A φ k f) := by
  change (φ.ofTensorPower k).hom.moduleMap.val.app (op (fiberTube hp.continuous U))
    ((verticalTwistDirectImageIso e hp ho hs hpr hconn
      (floorDivisor_nonneg ho hpr.isClosedMap hs h k)
      (hasVerticalOrderAt_floorDivisor ho hpr.isClosedMap hs h k) (A.power k)).hom.val.app (op U)
        (((A.power k).tensor (CurveDivisor.line (floorDivisor ho hpr.isClosedMap hs h k))).toOpen U f)) = _
  have hh := verticalTwistDirectImageIso_hom_app e hp ho hs hpr hconn
    (floorDivisor_nonneg ho hpr.isClosedMap hs h k)
    (hasVerticalOrderAt_floorDivisor ho hpr.isClosedMap hs h k) (A.power k) U
    (((A.power k).tensor (CurveDivisor.line (floorDivisor ho hpr.isClosedMap hs h k))).toOpen U f)
  apply Subtype.ext
  funext x
  have hhx := congrFun (congrArg Subtype.val hh) x
  change (φ.ofTensorPower k).hom.val x.val *
    (show ((A.power k).pullback hp |>.tensor (L.power k)).sectionsOn (fiberTube hp.continuous U) from
      (verticalTwistDirectImageIso e hp ho hs hpr hconn
        (floorDivisor_nonneg ho hpr.isClosedMap hs h k)
        (hasVerticalOrderAt_floorDivisor ho hpr.isClosedMap hs h k) (A.power k)).hom.val.app (op U)
        (((A.power k).tensor (CurveDivisor.line (floorDivisor ho hpr.isClosedMap hs h k))).toOpen U f)).val x = _
  rw [hhx]
  rfl

end ComplexGeometry.LineCocycle
