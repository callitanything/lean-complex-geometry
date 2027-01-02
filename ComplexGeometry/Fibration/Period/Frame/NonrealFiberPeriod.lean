module

public import ComplexGeometry.Sheaf.Coefficient.Map.LocalIntegralMap
import ComplexGeometry.Fibration.Period.Frame.IntegerPeriodRatio
import ComplexGeometry.Sheaf.Fiber.Evaluation.FiberCoefficientLift
import ComplexGeometry.Sheaf.Fiber.Reduced.SmoothFiberScalar
public import ComplexGeometry.Algebra.AbelianGroup.IntegerBasisPair

/-!
# A relation between local images of an integral frame has non-real coefficient
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {E : Type*} {X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {U V W : Opens B}

variable [T2Space X] (hpr : IsProperMap p) (b : B)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F ↥(p ⁻¹' {b})]
  (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : ↥(p ⁻¹' {b}) → X))
  [IsManifold 𝓘(ℂ, F) ∞ ↥(p ⁻¹' {b})] [PreconnectedSpace ↥(p ⁻¹' {b})]

include hi

set_option backward.isDefEq.respectTransparency false in
theorem im_ne_zero_of_fiber_period (hb : b ∈ U)
    {s t : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U}
    (h : IsIntegerBasisPair (integralFirstValue (⟨p, hp.continuous⟩ : C(X, B)) hpr b hb s)
      (integralFirstValue (⟨p, hp.continuous⟩ : C(X, B)) hpr b hb t))
    (r : HolomorphicFunction ℂ U)
    (hr : r • localIntegralToHolomorphic hp U s = localIntegralToHolomorphic hp U t) :
    (r ⟨b, hb⟩).im ≠ 0 := by
  let : CompactSpace ↥(p ⁻¹' {b}) :=
    isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
  intro him
  apply h.ne_real_smul_holomorphic F (r ⟨b, hb⟩).re
  have hh := congrArg (fun v ↦ (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb v) hr
  rw [holomorphicFirstGerm_smul hp b hb hi] at hh
  change (r ⟨b, hb⟩) •
      (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb
        (localCoefficientSection hp (Int.castRingHom ℂ).toAddMonoidHom U s) =
      (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb
        (localCoefficientSection hp (Int.castRingHom ℂ).toAddMonoidHom U t) at hh
  rw [holomorphicFirstGerm_localCoefficientSection hp b hb hi hpr,
    holomorphicFirstGerm_localCoefficientSection hp b hb hi hpr] at hh
  have hreal : (((r ⟨b, hb⟩).re : ℝ) : ℂ) = r ⟨b, hb⟩ := by
    apply Complex.ext <;> simp [him]
  rw [hreal]
  exact hh

end ComplexGeometry
