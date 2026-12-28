module

public import ComplexGeometry.Torus.EllipticCurve.Nontrivial
public import ComplexGeometry.Torus.Hom
public import ComplexGeometry.Surface.Bielliptic.Presentation.Quotient
public import ComplexGeometry.Torus.EllipticCurve.Isogeny

/-!
# The fibrewise rotation differs from the identity by an isogeny
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

attribute [local instance] nontrivial_ellipticQuotient

variable {n m : ℕ} (d : BiellipticData n m)

theorem BiellipticData.exists_rotation_isogeny :
    ∃ q : EllipticQuotient d.fibre →+ EllipticQuotient d.fibre,
      IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ q ∧ IsEllipticIsogeny q ∧
      ∀ y, q (translationProjection d.fibre y) + translationProjection d.fibre y =
        translationProjection d.fibre (d.c * y) := by
  let A : ℂ →L[ℂ] ℂ := (d.c - 1) • ContinuousLinearMap.id ℂ ℂ
  have hA (v : ℂ) (hv : v ∈ d.fibre) : A v ∈ d.fibre := by
    change (d.c - 1) * v ∈ d.fibre
    simpa only [sub_mul, one_mul] using d.fibre.sub_mem (d.preserves v hv) hv
  obtain ⟨q, ⟨hq, he⟩, _⟩ := existsUnique_torusHom_of_linear d.fibre d.fibre A hA
  have hc : d.c - 1 ≠ 0 := sub_ne_zero.mpr (d.primitive.ne_one d.nontrivial)
  have hsur : Surjective q := by
    intro y
    obtain ⟨w, rfl⟩ := (show Surjective (translationProjection d.fibre) from Quotient.mk_surjective) y
    refine ⟨translationProjection d.fibre ((d.c - 1)⁻¹ * w), ?_⟩
    rw [he]
    change translationProjection d.fibre ((d.c - 1) * ((d.c - 1)⁻¹ * w)) = _
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hn : q ≠ 0 := by
    intro hz
    obtain ⟨y, hy⟩ := exists_ne (0 : EllipticQuotient d.fibre)
    obtain ⟨x, hx⟩ := hsur y
    apply hy
    rw [← hx, hz]
    rfl
  obtain ⟨hisog, hlocal⟩ := isEllipticIsogeny_of_ne_zero hq hn
  refine ⟨q, hlocal, hisog, ?_⟩
  intro y
  rw [he]
  change translationProjection d.fibre ((d.c - 1) * y) + translationProjection d.fibre y = _
  rw [← Submodule.orbitRelQuotient_mk_add]
  congr 1
  ring

end ComplexGeometry
