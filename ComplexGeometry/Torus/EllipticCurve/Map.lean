module

public import ComplexGeometry.Torus.MapLift
public import ComplexGeometry.Surface.EllipticBundle.Coordinates
public import ComplexGeometry.Manifold.Quotient.QuotientModels

/-!
# Nonconstant holomorphic maps of elliptic curves are local biholomorphisms
-/

public section

open Function Set Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {B K : Submodule ℤ ℂ} [DiscreteTopology B] [DiscreteTopology K] [IsZLattice ℝ B]

theorem isLocalDiffeomorph_ellipticMap {f : EllipticQuotient B → EllipticQuotient K}
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ f) (hn : ∃ x y, f x ≠ f y) :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ f := by
  obtain ⟨A, b, _, hA⟩ := exists_affine_torus_lift B K hf
  have hform (z : ℂ) : A z = A 1 * z := by
    simpa only [smul_eq_mul, mul_one, mul_comm] using A.map_smul z (1 : ℂ)
  have ha : A 1 ≠ 0 := by
    intro hzero
    obtain ⟨x, y, hxy⟩ := hn
    obtain ⟨u, rfl⟩ := (show Surjective (translationProjection B) from Quotient.mk_surjective) x
    obtain ⟨v, rfl⟩ := (show Surjective (translationProjection B) from Quotient.mk_surjective) y
    apply hxy
    rw [hA u, hA v, hform u, hform v, hzero]
    simp
  let d : ℂ ≃ₘ[ℂ] ℂ :=
    { toEquiv :=
        { toFun := fun z ↦ A 1 * z + b
          invFun := fun z ↦ (A 1)⁻¹ * (z - b)
          left_inv := by intro z; simp [ha]
          right_inv := by intro z; simp [ha] }
      contMDiff_toFun := ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff }
  apply isLocalDiffeomorph_of_surjective_chart (isLocalDiffeomorph_translationProjection B)
    (show Surjective (translationProjection B) from Quotient.mk_surjective)
  have he : f ∘ translationProjection B = translationProjection K ∘ d := by
    funext z
    exact (hA z).trans (by rw [hform]; rfl)
  rw [he]
  intro z
  exact (d.isLocalDiffeomorph z).comp _ _ (isLocalDiffeomorph_translationProjection K _)

end ComplexGeometry
