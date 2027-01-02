module

import ComplexGeometry.Surface.Blowup.Canonical.Exceptional
import ComplexGeometry.Surface.Blowup.Chart.AdaptedBlowup
import ComplexGeometry.Surface.Blowup.Lift.GluingLifts
public import ComplexGeometry.Surface.Blowup.PointBlowupAtlas
public import Mathlib.Geometry.Manifold.Diffeomorph
import ComplexGeometry.Surface.Blowup.Chart.LocalCoordinates
import ComplexGeometry.Surface.Blowup.PointBlowupManifold

/-!
# Comparison of point blow-ups in different model coordinates

The comparison is characterized by its action over the original surface. Its restriction
to the exceptional fiber need not preserve the chosen parametrizations.
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (e e' : E ≃L[ℂ] ℂ × ℂ) (a : X)

private theorem dense_off_blowdown : Dense {p : PointBlowup e a | blowdown e a p ≠ a} := by
  let : T1Space X := ChartedSpace.t1Space E X
  apply (dense_image_lift e a).mono
  rintro p ⟨x,hx,rfl⟩
  exact hx

private theorem local_coordinate_lift (p : PointBlowup e a) :
    ∃ g : PointBlowup e a → PointBlowup e' a,
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ g p ∧
      blowdown e' a ∘ g =ᶠ[𝓝 p] blowdown e a := by
  let : T1Space X := ChartedSpace.t1Space E X
  by_cases hp : blowdown e a p = a
  · obtain ⟨c,b,ψ,_,hψ,hlocal,hbase⟩ :=
      exists_adapted_chart e a (isLocalDiffeomorphAt_centeredChart_symm e' a)
        (centeredChart_symm_zero e' a) hp
    have hv : hlocal.localInverse p = (0,b) := by
      rw [← hψ]
      exact hlocal.localInverse_left_inv hlocal.localInverse_mem_target
    have ht : (0,b) ∈ (coord e' a c).target := by
      change model c (0,b) ∈ (centeredChart e' a).target
      rw [(model_eq_zero c (0,b)).mpr rfl]
      exact zero_mem_centeredChart_target e' a
    have hI := hlocal.localInverse_isLocalDiffeomorphAt
    rw [hψ] at hI
    have hcont : Tendsto hlocal.localInverse (𝓝 p) (𝓝 (0,b)) := by
      have h := hlocal.continuousAt_localInverse.tendsto
      rw [hψ, hv] at h
      exact h
    refine ⟨(coord e' a c).symm ∘ hlocal.localInverse, ?_, ?_⟩
    · rw [← hv] at ht
      exact (contMDiffAt_coord_symm e' a c ht).comp p hI.contMDiffAt
    · have he := hlocal.localInverse_eventuallyEq_right
      rw [hψ] at he
      filter_upwards [he,hcont.eventually hbase] with q hq hq'
      change ((coord e' a c).symm (hlocal.localInverse q)).base = blowdown e a q
      change blowdown e a (ψ (hlocal.localInverse q)) =
        (centeredChart e' a).symm (model c (hlocal.localInverse q)) at hq'
      rw [base_coord_symm, ← hq']
      exact congrArg (blowdown e a) hq
  · refine ⟨lift e' a ∘ blowdown e a, ?_, ?_⟩
    · exact (contMDiffAt_lift e' a hp).comp p (contMDiff_blowdown e a p)
    · exact Eventually.of_forall fun _ ↦ rfl

private theorem existsUnique_coordinateLift :
    ∃! g : PointBlowup e a → PointBlowup e' a,
      ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ g ∧ blowdown e' a ∘ g = blowdown e a := by
  let : T1Space X := ChartedSpace.t1Space E X
  exact existsUnique_lift_of_germs e' a (dense_off_blowdown e a) (local_coordinate_lift e e' a)

private noncomputable def coordinateLift : PointBlowup e a → PointBlowup e' a :=
  (existsUnique_coordinateLift e e' a).exists.choose

private theorem coordinateLift_property :
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (coordinateLift e e' a) ∧
      blowdown e' a ∘ coordinateLift e e' a = blowdown e a :=
  (existsUnique_coordinateLift e e' a).exists.choose_spec

private theorem coordinateLift_comp : coordinateLift e' e a ∘ coordinateLift e e' a = id := by
  let : T1Space X := ChartedSpace.t1Space E X
  obtain ⟨u,hu,huniq⟩ := existsUnique_coordinateLift e e a
  have hcomp : blowdown e a ∘ (coordinateLift e' e a ∘ coordinateLift e e' a) = blowdown e a := by
    funext p
    change blowdown e a (coordinateLift e' e a (coordinateLift e e' a p)) = blowdown e a p
    rw [show blowdown e a (coordinateLift e' e a (coordinateLift e e' a p)) =
      blowdown e' a (coordinateLift e e' a p) from congrFun (coordinateLift_property e' e a).2 _]
    exact congrFun (coordinateLift_property e e' a).2 p
  have h₁ := huniq _ ⟨(coordinateLift_property e' e a).1.comp (coordinateLift_property e e' a).1,hcomp⟩
  have h₂ := huniq id ⟨contMDiff_id,rfl⟩
  exact h₁.trans h₂.symm

private theorem existsUnique_coordinateEquiv :
    ∃! φ : PointBlowup e a ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ PointBlowup e' a,
      ∀ p, blowdown e' a (φ p) = blowdown e a p := by
  let : T1Space X := ChartedSpace.t1Space E X
  let φ : PointBlowup e a ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ PointBlowup e' a :=
    { toEquiv := ⟨coordinateLift e e' a, coordinateLift e' e a,
        fun p ↦ congrFun (coordinateLift_comp e e' a) p,
        fun p ↦ congrFun (coordinateLift_comp e' e a) p⟩
      contMDiff_toFun := (coordinateLift_property e e' a).1
      contMDiff_invFun := (coordinateLift_property e' e a).1 }
  refine ⟨φ, fun p ↦ congrFun (coordinateLift_property e e' a).2 p, ?_⟩
  intro ψ hψ
  apply Diffeomorph.ext
  intro p
  exact congrFun ((existsUnique_coordinateLift e e' a).unique
    ⟨ψ.contMDiff, funext hψ⟩ (coordinateLift_property e e' a)) p

/-- The unique biholomorphism over the original complex surface between
point blow-ups constructed with two model identifications. -/
noncomputable def coordinateEquiv :
    PointBlowup e a ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ PointBlowup e' a :=
  (existsUnique_coordinateEquiv e e' a).exists.choose

/-- The coordinate comparison commutes with blowdown. -/
theorem coordinateEquiv_blowdown (p : PointBlowup e a) :
    blowdown e' a (coordinateEquiv e e' a p) = blowdown e a p :=
  (existsUnique_coordinateEquiv e e' a).exists.choose_spec p

/-- A biholomorphism over the original surface is the coordinate comparison. -/
theorem coordinateEquiv_unique
    (φ : PointBlowup e a ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ PointBlowup e' a)
    (hφ : ∀ p, blowdown e' a (φ p) = blowdown e a p) : φ = coordinateEquiv e e' a :=
  (existsUnique_coordinateEquiv e e' a).unique hφ
    (existsUnique_coordinateEquiv e e' a).exists.choose_spec

/-- The coordinate comparison carries the exceptional fiber onto the exceptional fiber. -/
theorem coordinateEquiv_exceptional :
    coordinateEquiv e e' a '' range (exceptional e a) = range (exceptional e' a) := by
  rw [range_exceptional, range_exceptional]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change blowdown e a x = a at hx
    change blowdown e' a (coordinateEquiv e e' a x) = a
    rw [coordinateEquiv_blowdown, hx]
  · intro hy
    refine ⟨(coordinateEquiv e e' a).symm y, ?_, (coordinateEquiv e e' a).apply_symm_apply y⟩
    change blowdown e a ((coordinateEquiv e e' a).symm y) = a
    rw [← coordinateEquiv_blowdown e e' a, (coordinateEquiv e e' a).apply_symm_apply]
    exact hy

end ComplexGeometry.PointBlowup
