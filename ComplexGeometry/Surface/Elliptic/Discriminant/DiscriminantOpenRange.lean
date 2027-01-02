module

import ComplexGeometry.Surface.Elliptic.Discriminant.DiscriminantLift
import ComplexGeometry.Manifold.Open.OpenDifferential
public import ComplexGeometry.Surface.Elliptic.Discriminant.RegularDiscriminant

/-!
# A lifted parameter proper over its open image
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
  {q : Y → X} {u : Y → ℂ} {W : Y → E}

theorem discriminant_ne_zero_of_lift_on_range
    (hu : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ u) (ho : IsOpenMap u)
    (hpr : IsProperMap (Set.rangeFactorization u))
    (hd : ∀ y, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) u y))
    (hc : ∀ c, IsPreconnected (u ⁻¹' {c}))
    (hq : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ q)
    (hi : ∀ y, p (q y) ∈ D.R.domain i)
    (hv : ∀ y, IsHolomorphicVectorFieldAt W y) (hn : ∀ y, W y ≠ 0)
    (ht : ∀ y, modelDifferential E ℂ u y (W y) = 0)
    (hr : ∀ y, modelDifferential E E q y (W y) =
      verticalField f.holomorphic f.surjective D.R D.U D.correction D.e i (q y))
    {A : Set Y} (hA : Dense A)
    (ha : ∀ y ∈ A, p (q y) ∈ verticalFlowDomain f.holomorphic D.R D.e i ∧
      InjOn q (u ⁻¹' {u y}))
    (y : Y) : D.discriminant.val (p (q y)) ≠ 0 := by
  let U : Opens ℂ := ⟨range u,ho.isOpen_range⟩
  let v : Y → U := rangeFactorization u
  have h : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ v := (ContMDiff.subtypeVal_comp_iff U v).mp hu
  have he (z : Y) : modelDifferential E ℂ v z = modelDifferential E ℂ u z := by
    have he' : modelDifferential E ℂ u z =
        (modelDifferential ℂ ℂ (Subtype.val : U → ℂ) (v z)).comp (modelDifferential E ℂ v z) :=
      congrArg ContinuousLinearMap.toLinearMap
        (mfderiv_comp z ((contMDiff_subtypeVal (I := 𝓘(ℂ)) (U := U) (n := ∞) (v z)).mdifferentiableAt
          (by simp)) ((h z).mdifferentiableAt (by simp)))
    rw [modelDifferential_openVal] at he'
    exact he'.symm
  have hvd (z : Y) : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) v z) := by
    change Surjective (modelDifferential E ℂ v z)
    rw [he]
    exact hd z
  have hf (c : U) : v ⁻¹' {c} = u ⁻¹' {c.val} := by
    ext z
    exact Subtype.ext_iff
  refine D.discriminant_ne_zero_of_lift h hpr hvd (fun c ↦ ?_) hq hi hv hn
    (fun z ↦ by rw [he,ht]) hr hA (fun z hz ↦ ?_) y
  · rw [hf]
    exact hc _
  rw [hf]
  exact ha z hz

end ComplexGeometry.IsEllipticFibration.PeriodData
