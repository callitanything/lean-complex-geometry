module

import ComplexGeometry.Curve.Canonical.CurveCanonicalDegree
import ComplexGeometry.LineBundle.Canonical.JacobianRegular
import ComplexGeometry.LineBundle.Section.Compact
public import ComplexGeometry.Curve.RiemannRoch.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Maps onto a curve of genus one without ramification
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {B C : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
  [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [T2Space C] [CompactSpace C] [ConnectedSpace C]
  {r : C → B} (hr : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ r) (hs : Surjective r) (hb : curveGenus B = 1)

include hr hs hb in
/-- The determinant is a nonzero map from a trivial line. It has
no zeros exactly when the canonical bundle of the source is trivial. -/
theorem curveGenus_eq_one_iff_surjective_mfderiv :
    curveGenus C = 1 ↔ ∀ c, Surjective (mfderiv 𝓘(ℂ) 𝓘(ℂ) r c) := by
  let K := (canonicalLine ℂ B).pullback hr
  have ht : K.IsTrivial := by
    obtain ⟨t,h⟩ := (isTrivial_canonicalLine_iff_genus_eq_one B).mpr hb
    exact ⟨(canonicalLine ℂ B).pullbackSections hr t,fun y ↦ h (r y)⟩
  have he (c : C) :
      (jacobianHom hr).val c ≠ 0 ↔ Surjective (mfderiv 𝓘(ℂ) 𝓘(ℂ) r c) := by
    rw [jacobianHom_eq_det,ne_eq,LinearMap.det_eq_zero_iff_ker_ne_bot,not_ne_iff,
      LinearMap.ker_eq_bot,LinearMap.injective_iff_surjective]
    rfl
  rw [← isTrivial_canonicalLine_iff_genus_eq_one]
  constructor
  · intro h c
    obtain ⟨a⟩ := (isTrivial_iff_iso K).mp ht
    obtain ⟨b⟩ := (isTrivial_iff_iso _).mp h
    have hJ : (K.homLine (canonicalLine ℂ C)).IsTrivial :=
      isTrivial_homLine_iff.mpr ⟨a.symm.trans b⟩
    have hT : (K.homLine (canonicalLine ℂ C)).IsTorsion :=
      ⟨1,Nat.one_pos,isTrivial_power hJ _⟩
    exact (he c).mp (hT.nowhere_zero
      (jacobianHom_ne_zero_of_surjective hr hr.continuous.isProperMap hs) c)
  · intro h
    let a : K.Iso (canonicalLine ℂ C) := ⟨jacobianHom hr,fun c ↦ (he c).mpr (h c)⟩
    exact a.isTrivial_iff.mp ht

end ComplexGeometry
