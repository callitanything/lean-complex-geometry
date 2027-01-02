module

import ComplexGeometry.Surface.Bielliptic.Presentation.Quotient
public import ComplexGeometry.Manifold.Product.ComplexProductModel
public import ComplexGeometry.Surface.Bielliptic.Presentation.Product
public import ComplexGeometry.Surface.EllipticBundle.Coordinates

/-!
# Fiber-first coordinates on the product cover of a bi-elliptic surface
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

attribute [local instance 100] productCharts

variable {n m : ℕ} (d : BiellipticData n m)

theorem BiellipticData.exists_fiberProductChart :
    ∃ q : (EllipticQuotient d.fiber × EllipticQuotient d.base) ≃ₘ^∞⟮𝓘(ℂ, ℂ × ℂ),
        𝓘(ℂ, ℂ × ℂ)⟯ d.Product,
      ∀ x y, q (translationProjection d.fiber y, translationProjection d.base x) =
        d.project (x, y) := by
  obtain ⟨e, he⟩ := d.exists_product_equiv
  let s := Diffeomorph.prodComm 𝓘(ℂ) 𝓘(ℂ)
    (EllipticQuotient d.fiber) (EllipticQuotient d.base) ∞
  let : ChartedSpace (ℂ × ℂ) (ℂ × ℂ) := chartedSpaceSelf _
  let q := s.trans e.symm
  refine ⟨{ toEquiv := q.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }, ?_⟩
  · nth_rw 1 [modelWithCornersSelf_prod]
    exact q.contMDiff_toFun
  · nth_rw 2 [modelWithCornersSelf_prod]
    exact q.contMDiff_invFun
  · intro x y
    apply e.injective
    change e (e.symm (translationProjection d.base x, translationProjection d.fiber y)) =
      e (d.project (x, y))
    rw [e.apply_symm_apply]
    exact (congrFun he (x, y)).symm

end ComplexGeometry
