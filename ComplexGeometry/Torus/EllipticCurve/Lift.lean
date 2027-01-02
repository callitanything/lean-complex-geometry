module

import ComplexGeometry.Algebra.Lattice.Rotation.EllipticUnit
import ComplexGeometry.Manifold.Covering.Lift.LocalLift
public import ComplexGeometry.Torus.TranslationProjection
import ComplexGeometry.Analysis.Lattice.Affine.Basic

/-!
# Linear parts of lifts of automorphisms of an elliptic curve
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

theorem affine_of_elliptic_lift (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
    (α : AddAction.orbitRel.Quotient L ℂ ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AddAction.orbitRel.Quotient L ℂ)
    {f : ℂ → ℂ} (hf : Continuous f)
    (he : ∀ z, translationProjection L (f z) = α (translationProjection L z)) :
    ∃ c : ℂ, (∀ z, f z = c * z + f 0) ∧ (∀ z, c * z ∈ L ↔ z ∈ L) ∧
      (orderOf c = 1 ∨ orderOf c = 2 ∨ orderOf c = 3 ∨ orderOf c = 4 ∨ orderOf c = 6) := by
  classical
  let q := translationProjection L
  have hq := isLocalDiffeomorph_translationProjection L
  have hp : IsLocalDiffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (α ∘ q) :=
    fun z ↦ (hq z).comp _ _ (α.isLocalDiffeomorph _)
  have heq : q ∘ f = α ∘ q := funext he
  have hfd := isLocalDiffeomorph_of_lift hq hp hf heq
  have hperiod (v : ℂ) (hv : v ∈ L) (z : ℂ) : f (z + 1 • v) - f z ∈ L := by
    apply (translationProjection_eq_iff L).mp
    change q (f (z + 1 • v)) = q (f z)
    rw [show q (f (z + 1 • v)) = α (q (z + 1 • v)) from he _,
      show q (f z) = α (q z) from he _]
    congr 1
    simpa only [one_smul] using periodic_translationProjection L hv z
  obtain ⟨hA, hlin⟩ := affine_of_lattice_periods L
    (contMDiff_iff_contDiff.mp hfd.contMDiff) (m := 1) (by decide) hperiod
  let c := fderiv ℂ f 0 1
  have hA' (z : ℂ) : f z = c * z + f 0 := by
    rw [hA z]
    have hz : z = z • (1 : ℂ) := by simp [smul_eq_mul]
    conv_lhs => rw [hz]
    simp [c, smul_eq_mul, mul_comm]
  have hc : c ≠ 0 := by
    intro hc0
    have hfconst : f = fun _ ↦ f 0 := by
      funext z
      simpa [hc0] using hA' z
    have hopen := hfd.isOpenMap Set.univ isOpen_univ
    rw [hfconst] at hopen
    have hs : IsOpen ({f 0} : Set ℂ) := by simpa using hopen
    exact not_isOpen_singleton (f 0) hs
  have hL' (z : ℂ) : c * z ∈ L ↔ z ∈ L := by
    constructor
    · intro hz
      have hqeq : q (f z) = q (f 0) := (translationProjection_eq_iff L).mpr (by
        rw [hA' z, add_sub_cancel_right]
        exact hz)
      have halpha : α (q z) = α (q 0) := by
        calc
          α (q z) = q (f z) := (he z).symm
          _ = q (f 0) := hqeq
          _ = α (q 0) := he 0
      have hqz : q z = q 0 := α.injective halpha
      have := (translationProjection_eq_iff L).mp hqz
      simpa using this
    · intro hz
      have h := hlin z hz
      have hz' : fderiv ℂ f 0 z = c * z := by
        have hh := hA z
        rw [hA' z] at hh
        exact add_right_cancel hh.symm
      simpa [hz'] using h
  exact ⟨c, hA', hL', orderOf_elliptic_unit L hc hL'⟩

end ComplexGeometry
