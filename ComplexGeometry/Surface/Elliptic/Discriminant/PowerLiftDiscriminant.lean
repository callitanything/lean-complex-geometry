module

import ComplexGeometry.Surface.Elliptic.Discriminant.DiscriminantOpenRange
import ComplexGeometry.Manifold.VectorField.VelocityLift
import ComplexGeometry.Surface.Fibration.VerticalField.DenseVelocityKernel
public import ComplexGeometry.Surface.Elliptic.Discriminant.RegularDiscriminant
import ComplexGeometry.Surface.Elliptic.Flow.VerticalFieldChange

/-!
# Discriminant at a multiple fiber via an unramified cover
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration.PeriodData

open LineCocycle CategoryTheory

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} {f : IsEllipticFibration E p} (D : f.PeriodData)
  {i : B}

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [T2Space Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  {q : Y → X} {u : Y → ℂ}

theorem discriminant_ne_zero_of_power_lift
    (hu : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ u) (ho : IsOpenMap u)
    (hpr : IsProperMap (Set.rangeFactorization u))
    (hd : ∀ y, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) u y))
    (hc : ∀ c, IsPreconnected (u ⁻¹' {c}))
    (hq : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ q)
    (hi : ∀ y, p (q y) ∈ D.R.domain i)
    (hn : ∀ y, verticalField f.holomorphic f.surjective D.R D.U D.correction D.e i (q y) ≠ 0)
    {m : ℕ} (hm : 0 < m) {t : B → ℂ}
    (ht : ∀ y, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ t (p (q y)))
    (he : (fun y ↦ u y ^ m) = t ∘ p ∘ q)
    (ha : ∀ y, u y ≠ 0 → p (q y) ∈ verticalFlowDomain f.holomorphic D.R D.e i ∧
      InjOn q (u ⁻¹' {u y}))
    (y : Y) : D.discriminant.val (p (q y)) ≠ 0 := by
  have hv (z : Y) := holomorphic_verticalField f.holomorphic f.surjective D.R D.U
    D.correction D.e (hi z)
  obtain ⟨W,hW,hw,hr⟩ := exists_nonzero_velocity_lift hq hv hn
  refine D.discriminant_ne_zero_of_lift_on_range hu ho hpr hd hc hq.contMDiff hi hW hw
    (velocity_zero_of_pow hm hu ho hW ?_) hr ((dense_compl_singleton (0 : ℂ)).preimage ho) ha y
  intro z
  have h := (velocity_comp_eq (hq.contMDiff z) (f.holomorphic (q z)) (hr z)).trans
    (modelDifferential_verticalField f.holomorphic f.surjective D.R D.U D.correction D.e (hi z))
  rw [he]
  have he' : modelDifferential E ℂ (t ∘ p ∘ q) z =
      (modelDifferential ℂ ℂ t (p (q z))).comp (modelDifferential E ℂ (p ∘ q) z) :=
    congrArg ContinuousLinearMap.toLinearMap
      (mfderiv_comp z ((ht z).mdifferentiableAt (by simp))
        ((f.holomorphic.comp hq.contMDiff z).mdifferentiableAt (by simp)))
  rw [he', LinearMap.comp_apply,h,map_zero]

end ComplexGeometry.IsEllipticFibration.PeriodData
