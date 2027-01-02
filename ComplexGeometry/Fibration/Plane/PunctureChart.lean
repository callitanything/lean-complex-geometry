module

import ComplexGeometry.Curve.Sphere.Charts
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Card
public import ComplexGeometry.Curve.Sphere.Inversion

/-!
# An affine chart adapted to a puncture of the Riemann sphere
-/

public section

open Filter Function Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

namespace RiemannSphere

theorem exists_homeomorph_to_infinity (p : RiemannSphere) :
    ∃ e : RiemannSphere ≃ₜ RiemannSphere, e p = infinity := by
  induction p using OnePoint.rec with
  | infty => exact ⟨Homeomorph.refl _, rfl⟩
  | coe z =>
    let t : ℂ ≃ₜ ℂ := Homeomorph.addRight (-z)
    refine ⟨t.onePointCongr.trans inversion, ?_⟩
    change reciprocal (t.onePointCongr (z : RiemannSphere)) = infinity
    rw [Homeomorph.onePointCongr_apply]
    change reciprocal ((z + -z : ℂ) : RiemannSphere) = infinity
    simp

/-- Move a chosen puncture to infinity and retain all remaining punctures
in one affine chart. -/
theorem exists_punctured_plane {S : Set RiemannSphere} (hs : S.Finite) (hn : S.Nonempty) :
    ∃ A : Set ℂ, A.Finite ∧ Nat.card S = Nat.card A + 1 ∧
      Nonempty (↥(Sᶜ : Set RiemannSphere) ≃ₜ ↥(Aᶜ : Set ℂ)) := by
  classical
  obtain ⟨p, hp⟩ := hn
  obtain ⟨e, he⟩ := exists_homeomorph_to_infinity p
  let S' : Set RiemannSphere := e '' S
  let A : Set ℂ := (OnePoint.some : ℂ → RiemannSphere) ⁻¹' S'
  have hS : S'.Finite := hs.image e
  have hA : A.Finite := hS.preimage OnePoint.coe_injective.injOn
  have hinf : infinity ∈ S' := ⟨p, hp, he⟩
  have hS' : S' = insert infinity ((OnePoint.some : ℂ → RiemannSphere) '' A) := by
    ext q
    induction q using OnePoint.rec with
    | infty => simp [hinf]
    | coe z =>
      simp only [Set.mem_insert_iff, Set.mem_image, OnePoint.coe_ne_infty, false_or]
      constructor
      · intro hz
        exact ⟨z, hz, rfl⟩
      · rintro ⟨w, hw, hwz⟩
        have hw' : w = z := OnePoint.coe_injective hwz
        subst w
        exact hw
  have hcard : Nat.card S = Nat.card A + 1 := by
    have hecard : Nat.card S = Nat.card S' := Nat.card_congr (e.image S).toEquiv
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hecard ⊢
    have hnot : infinity ∉ (OnePoint.some : ℂ → RiemannSphere) '' A := by
      rintro ⟨z, hz, hzero⟩
      exact OnePoint.coe_ne_infty z hzero
    rw [hecard, hS', Set.ncard_insert_of_notMem hnot (hA.image _),
      Set.ncard_image_of_injective _ OnePoint.coe_injective]
  let h₁ : ↥(Sᶜ : Set RiemannSphere) ≃ₜ ↥(S'ᶜ : Set RiemannSphere) :=
    e.subtype (fun q ↦ by
      change q ∉ S ↔ e q ∉ e '' S
      simp only [Set.mem_image, not_exists, not_and]
      exact ⟨fun h y hy heq ↦ h (e.injective heq ▸ hy),
        fun h hq ↦ h q hq rfl⟩)
  let h₂ : ↥(S'ᶜ : Set RiemannSphere) ≃ₜ ↥(Aᶜ : Set ℂ) := {
    toFun := fun q ↦ ⟨affine q.val, by
      intro hq
      have hsrc : q.val ∈ affine.source := by
        change q.val ≠ infinity
        intro heq
        exact q.property (heq ▸ hinf)
      have hh : (affine.symm (affine q.val) : RiemannSphere) ∈ S' := hq
      rw [affine.left_inv hsrc] at hh
      exact q.property hh⟩
    invFun := fun z ↦ ⟨(z.val : RiemannSphere), z.property⟩
    left_inv := by
      intro q
      apply Subtype.ext
      have hsrc : q.val ∈ affine.source := by
        change q.val ≠ infinity
        intro heq
        exact q.property (heq ▸ hinf)
      exact affine.left_inv hsrc
    right_inv := by
      intro z
      apply Subtype.ext
      rfl
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply affine.continuousOn.comp_continuous continuous_subtypeVal
      intro q
      change q.val ≠ infinity
      intro heq
      exact q.property (heq ▸ hinf)
    continuous_invFun := (OnePoint.continuous_coe.comp continuous_subtypeVal).subtype_mk _ }
  exact ⟨A, hA, hcard, ⟨h₁.trans h₂⟩⟩

end RiemannSphere

end ComplexGeometry
