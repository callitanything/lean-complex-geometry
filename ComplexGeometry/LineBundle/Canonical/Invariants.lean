module

import ComplexGeometry.LineBundle.Cohomology.EulerEquiv
public import ComplexGeometry.LineBundle.Canonical.JacobianModels
import ComplexGeometry.LineBundle.Picard.Order
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
public import ComplexGeometry.LineBundle.Cohomology.EquivPullback
public import ComplexGeometry.LineBundle.Tensor.Iso
public import ComplexGeometry.Manifold.Canonical.Ring.Order

/-!
# Canonical powers and the order of the canonical bundle after a change of model
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E F : Type*} {X Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]
  (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) [T2Space X]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ,F) ∞ Y]

/-- This comparison holds for all signed powers. -/
def canonicalPowerEquivOfDiffeomorph (e : F ≃ₗ[ℂ] E) (m : ℤ) :
    canonicalPower F Y m ≃ₗ[ℂ] canonicalPower E X m := by
  let L := (canonicalLine F Y).power m
  let χ : (L.pullback φ.contMDiff).Iso ((canonicalLine E X).power m) :=
    (jacobianIsoOfEquiv e φ.isLocalDiffeomorph).power m
  let u := (L.exists_cohomologyEquiv_of_equiv φ).choose 0
  exact (L.cohomologyZero.symm.trans
    (u.trans (L.pullback φ.contMDiff).cohomologyZero)).trans χ.sectionsEquivComplex

/-- In preferred charts the map on sections is composition multiplied
by the signed power of the determinant. -/
theorem canonicalPowerEquivOfDiffeomorph_apply (e : F ≃ₗ[ℂ] E) (m : ℤ)
    (s : canonicalPower F Y m) (x : X) :
    (canonicalPowerEquivOfDiffeomorph φ e m s).val x =
      LinearMap.det (e.toLinearMap.comp (modelDifferential E F φ x)) ^ m * s.val (φ x) := by
  let L := (canonicalLine F Y).power m
  have hu := (L.exists_cohomologyEquiv_of_equiv φ).choose_spec (L.cohomologyZero.symm s)
  erw [LinearEquiv.apply_symm_apply] at hu
  exact congrArg (fun t : (L.pullback φ.contMDiff).sections ↦
    LinearMap.det (e.toLinearMap.comp (modelDifferential E F φ x)) ^ m * t.val x) hu

variable [Nonempty X]

include φ

omit [T2Space X] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ,F) ∞ Y] in
private theorem modelEquiv_nonempty :
    Nonempty (F ≃ₗ[ℂ] E) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨((φ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).symm.toLinearEquiv⟩

omit [T2Space X] in
theorem canonicalOrder_diffeomorph :
    canonicalOrder E X = canonicalOrder F Y := by
  obtain ⟨e⟩ := modelEquiv_nonempty φ
  rw [← orderOf_canonicalLine, ← orderOf_canonicalLine, ←
    (jacobianIsoOfEquiv e φ.isLocalDiffeomorph).picardClass_eq]
  exact (canonicalLine F Y).orderOf_pullback_diffeomorph φ

theorem plurigenus_diffeomorph (m : ℕ) :
    plurigenus E X m = plurigenus F Y m := by
  obtain ⟨e⟩ := modelEquiv_nonempty φ
  exact (canonicalPowerEquivOfDiffeomorph φ e m).finrank_eq.symm

end ComplexGeometry
