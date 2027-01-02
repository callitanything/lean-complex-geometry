module

import ComplexGeometry.Torus.EllipticCurve.Nontrivial
import ComplexGeometry.Torus.Hom
import ComplexGeometry.Torus.EllipticCurve.Isogeny
public import ComplexGeometry.Surface.EllipticBundle.Coordinates

/-!
# Multiplication by a positive integer on an elliptic curve
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

attribute [local instance] nontrivial_ellipticQuotient

variable (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem nsmul_translationProjection (n : ℕ) (x : ℂ) :
    n • translationProjection L x = translationProjection L (n • x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [succ_nsmul, succ_nsmul, ih]
      exact (Submodule.orbitRelQuotient_mk_add L (n • x) x).symm

theorem isLocalDiffeomorph_elliptic_nsmul {n : ℕ} (hn : 0 < n) :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ (fun x : EllipticQuotient L ↦ n • x) := by
  let A : ℂ →L[ℂ] ℂ := (n : ℂ) • ContinuousLinearMap.id ℂ ℂ
  have hA (v : ℂ) (hv : v ∈ L) : A v ∈ L := by
    have hnv : n • v ∈ L := L.nsmul_mem hv n
    change (n : ℂ) * v ∈ L
    rw [← nsmul_eq_mul]
    exact hnv
  obtain ⟨q, ⟨hq, he⟩, _⟩ := existsUnique_torusHom_of_linear L L A hA
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsur : Surjective q := by
    intro y
    obtain ⟨w, rfl⟩ := (show Surjective (translationProjection L) from Quotient.mk_surjective) y
    refine ⟨translationProjection L ((n : ℂ)⁻¹ * w), ?_⟩
    rw [he]
    change translationProjection L ((n : ℂ) * ((n : ℂ)⁻¹ * w)) = _
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hqne : q ≠ 0 := by
    intro hz
    obtain ⟨y, hy⟩ := exists_ne (0 : EllipticQuotient L)
    obtain ⟨x, hx⟩ := hsur y
    apply hy
    rw [← hx, hz]
    rfl
  have hlocal := (isEllipticIsogeny_of_ne_zero hq hqne).2
  have heq : (fun x : EllipticQuotient L ↦ n • x) = q := by
    funext x
    obtain ⟨y, rfl⟩ := (show Surjective (translationProjection L) from Quotient.mk_surjective) x
    rw [nsmul_translationProjection, he]
    change translationProjection L (n • y) = translationProjection L ((n : ℂ) * y)
    rw [nsmul_eq_mul]
  rw [heq]
  exact hlocal

end ComplexGeometry
