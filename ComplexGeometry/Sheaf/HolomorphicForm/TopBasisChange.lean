module

public import ComplexGeometry.Sheaf.HolomorphicForm.TopDegree
public import ComplexGeometry.Sheaf.Cohomology.Basic

/-!
# Changes of basis for top forms

Evaluating a top form in a second basis multiplies its canonical coefficient by
`e.det e'`. The same factor occurs on cohomology. The model and manifold lie in
`Type` as required by the holomorphic form sheaf and its cohomology.
-/

public section

open CategoryTheory Opposite TopologicalSpace Module
open scoped ContDiff Manifold

namespace ComplexGeometry.HolomorphicForm

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The determinant between the bases induced by two coordinate maps is the determinant
of the transition from the second coordinates to the first. -/
theorem coordinateBases_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (a a' : E ≃L[ℂ] (Fin n → ℂ)) :
    ((Pi.basisFun ℂ (Fin n)).map a.symm.toLinearEquiv).det
        ((Pi.basisFun ℂ (Fin n)).map a'.symm.toLinearEquiv) =
      LinearMap.det (a.toContinuousLinearMap ∘L a'.symm.toContinuousLinearMap).toLinearMap := by
  rw [Basis.det_map]
  change (Pi.basisFun ℂ (Fin n)).det (a.toLinearEquiv ∘
    ((Pi.basisFun ℂ (Fin n)).map a'.symm.toLinearEquiv)) = _
  have h : a.toLinearEquiv ∘ ((Pi.basisFun ℂ (Fin n)).map a'.symm.toLinearEquiv) =
      ((a.toContinuousLinearMap ∘L a'.symm.toContinuousLinearMap).toLinearMap) ∘ Pi.basisFun ℂ (Fin n) := by
    funext i
    rfl
  rw [h, Basis.det_comp, Basis.det_self, mul_one]

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {n : ℕ} (e e' : Basis (Fin n) ℂ E)

/-- Evaluating in a second basis postcomposes the canonical-line map with its determinant. -/
theorem topIso_hom_change : (topIso X e').hom =
    (topIso X e).hom ≫ scalarEnd (canonicalLine E X).moduleSheaf (e.det e') := by
  ext U s
  let V : Opens X := unop U
  let t : sections E n V := s
  change (topIso X e').hom.val.app (op V) t =
    (scalarEnd (canonicalLine E X).moduleSheaf (e.det e')).val.app (op V)
      ((topIso X e).hom.val.app (op V) t)
  rw [topIso_hom_app, topIso_hom_app, scalarEnd_app]
  apply Subtype.ext
  funext x
  change topEquiv e' (t.val x) = e.det e' * topEquiv e (t.val x)
  exact topEquiv_change e e' _

/-- The same determinant relates the induced maps on cohomology in every degree. -/
theorem topIso_cohomology_change (q : ℕ) (x : moduleCohomology (moduleSheaf E X n) q) :
    moduleCohomologyMap q (topIso X e').hom x =
      (e.det e') • moduleCohomologyMap q (topIso X e).hom x := by
  rw [topIso_hom_change e e', moduleCohomologyMap_comp]
  rfl

end ComplexGeometry.HolomorphicForm
