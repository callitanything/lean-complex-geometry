module

import ComplexGeometry.Surface.Bielliptic.Presentation.ProductChart
import ComplexGeometry.Torus.EllipticCurve.Multiplication
import ComplexGeometry.Surface.Bielliptic.Group.Rotation
public import ComplexGeometry.Manifold.Product.ComplexProductModel
public import ComplexGeometry.Surface.Bielliptic.Presentation.Quotient

/-!
# A torsion shift and a fiber rotation in product coordinates
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

attribute [local instance 100] productCharts

variable {E : Type*} {Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] {n m : ℕ} {d : BiellipticData n m}
  {π : d.Product → Y}

theorem BiellipticData.IsPresentation.exists_coupled_action (hπ : d.IsPresentation E π) :
    ∃ e : (EllipticQuotient d.fiber × EllipticQuotient d.base) ≃ₘ^∞⟮𝓘(ℂ, ℂ × ℂ),
        𝓘(ℂ, ℂ × ℂ)⟯ d.Product,
      ∃ (q : EllipticQuotient d.fiber →+ EllipticQuotient d.fiber) (t : EllipticQuotient d.base),
        IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ q ∧ n • t = 0 ∧
          ∀ x b, π (e (q x + x, b + t)) = π (e (x, b)) := by
  obtain ⟨e, he⟩ := d.exists_fiberProductChart
  obtain ⟨q, hq, _, hrot⟩ := d.exists_rotation_isogeny
  refine ⟨e, q, translationProjection d.base d.b, hq, ?_, ?_⟩
  · rw [nsmul_translationProjection]
    change translationProjection d.base (n • d.b) = translationProjection d.base 0
    apply (translationProjection_eq_iff d.base).mpr
    simpa using (d.independent n 0).mpr ⟨dvd_rfl, dvd_zero m⟩
  · intro x b
    obtain ⟨y, rfl⟩ := (show Surjective (translationProjection d.fiber) from Quotient.mk_surjective) x
    obtain ⟨z, rfl⟩ := (show Surjective (translationProjection d.base) from Quotient.mk_surjective) b
    rw [hrot, ← Submodule.orbitRelQuotient_mk_add, he, he]
    symm
    apply (hπ.orbits _ _).mpr
    refine ⟨1, 0, ?_⟩
    simp [BiellipticData.transform]

end ComplexGeometry
