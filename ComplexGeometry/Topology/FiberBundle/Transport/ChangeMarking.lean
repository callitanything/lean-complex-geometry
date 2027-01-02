module

import ComplexGeometry.Topology.Cohomology.Rational.RationalHomeomorph
public import Mathlib.Topology.Homeomorph.Lemmas
public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback

/-!
# Comparing two markings with equal base values
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

open RationalCohomology

variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace F]
  {p : X → B} {a b c : B}
  (e : F ≃ₜ ↥(p ⁻¹' {a})) (d : F ≃ₜ ↥(p ⁻¹' {b})) (h : a = b)

/-- First use the marking at the source parameter, then take coordinates
in the marking at the target parameter. -/
def changeMarking : F ≃ₜ F :=
  (e.trans (Homeomorph.setCongr (by rw [h]))).trans d.symm

theorem changeMarking_apply (x : F) : (d (changeMarking e d h x)).val = (e x).val := by
  subst b
  exact congrArg Subtype.val (d.apply_symm_apply (e x))

theorem changeMarking_eq (x y : F) : changeMarking e d h x = y ↔ (e x).val = (d y).val := by
  rw [← changeMarking_apply e d h x]
  exact ⟨fun h' ↦ h' ▸ rfl,fun h' ↦ d.injective (Subtype.ext h')⟩

theorem changeMarking_self : changeMarking e e rfl = Homeomorph.refl F := by
  ext x
  exact (changeMarking_eq _ _ _ _ _).mpr rfl

theorem changeMarking_trans (g : F ≃ₜ ↥(p ⁻¹' {c})) (h' : b = c) :
    (changeMarking e d h).trans (changeMarking d g h') = changeMarking e g (h.trans h') := by
  ext x
  exact (changeMarking_eq d g h' _ _).mpr ((changeMarking_apply e d h x).trans
    (changeMarking_apply e g _ x).symm)

theorem pullback_changeMarking {n : ℕ} (x : RationalCohomology F n) :
    pullback e.symm.toContinuousMap n
      (pullback (changeMarking e d h).toContinuousMap n x) =
    pullback (d.symm.toContinuousMap.comp (Homeomorph.setCongr
      (show p ⁻¹' {a} = p ⁻¹' {b} by rw [h])).toContinuousMap) n x := by
  rw [pullback_comp_apply]
  congr 2
  ext y
  change (changeMarking e d h) (e.symm y) = d.symm _
  simp [changeMarking]

end ComplexGeometry
