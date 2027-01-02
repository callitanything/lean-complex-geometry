module

public import ComplexGeometry.Sheaf.Duality.TopPairing
public import ComplexGeometry.Sheaf.Duality.LineBundle

/-!
# Serre duality for a line bundle and top forms

On a compact Hausdorff complex manifold, top forms with values in the dual of a
line bundle give the second factor of the Serre pairing. Chosen model coordinates
identify this factor with cohomology of the line of homomorphisms to the canonical
line. The model and manifold are in `Type` as required by the top-form sheaf.
-/

public noncomputable section

open ComplexGeometry ComplexGeometry.ANNSComparison HolomorphicModule
open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry.SerreDuality

set_option maxRecDepth 2048
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
  {ι : Type*} (L : LineCocycle E M ι)

/-- Evaluation of top forms in coordinates identifies the dual coefficients with
homomorphisms from the line bundle to the canonical line. -/
@[expose] def lineTopCoefficientsIso : HolomorphicForm.coefficientSheaf n (moduleDual L.moduleSheaf) ≅
    (L.homLine (canonicalLine E M)).moduleSheaf :=
  HolomorphicForm.coefficientTopIso (coordinateBasis e) (moduleDual L.moduleSheaf) ≪≫
    dualLineIso E M L

/-- The corresponding cohomology groups are linearly equivalent in every degree. -/
def lineTopCohomologyEquiv (l : ℕ) :
    moduleCohomology (HolomorphicForm.coefficientSheaf n (moduleDual L.moduleSheaf)) l ≃ₗ[ℂ]
      (L.homLine (canonicalLine E M)).cohomology l :=
  moduleCohomologyEquiv l (lineTopCoefficientsIso E M e L)

/-- In degree zero the coefficient comparison identifies cohomology with global
canonical-valued homomorphisms. -/
def lineTopSectionsEquiv :
    moduleCohomology (HolomorphicForm.coefficientSheaf n (moduleDual L.moduleSheaf)) 0 ≃ₗ[ℂ]
      (L.homLine (canonicalLine E M)).sections :=
  (lineTopCohomologyEquiv E M e L 0).trans (L.homLine (canonicalLine E M)).cohomologyZero

/-- The coefficient isomorphism first evaluates a top form on the chosen basis
and then identifies the dual line coefficients. -/
theorem lineTopCoefficientsIso_eq : lineTopCoefficientsIso E M e L =
    HolomorphicForm.coefficientTopIso (coordinateBasis e) (moduleDual L.moduleSheaf) ≪≫
      dualLineIso E M L := rfl

/-- The cohomology comparison is induced by the coefficient isomorphism. -/
theorem lineTopCohomologyEquiv_apply (l : ℕ)
    (y : moduleCohomology (HolomorphicForm.coefficientSheaf n (moduleDual L.moduleSheaf)) l) :
    lineTopCohomologyEquiv E M e L l y =
      moduleCohomologyMap l (lineTopCoefficientsIso E M e L).hom y := by
  unfold lineTopCohomologyEquiv moduleCohomologyEquiv
  rfl

/-- The comparison in degree zero applies the cohomology isomorphism before
identifying zeroth cohomology with global sections. -/
theorem lineTopSectionsEquiv_apply
    (y : moduleCohomology (HolomorphicForm.coefficientSheaf n (moduleDual L.moduleSheaf)) 0) :
    lineTopSectionsEquiv E M e L y =
      (L.homLine (canonicalLine E M)).cohomologyZero (lineTopCohomologyEquiv E M e L 0 y) := by
  unfold lineTopSectionsEquiv
  rfl

variable [T2Space M] [CompactSpace M]

/-- The coordinate-free duality is the original line-bundle duality with the sign
arising from the order of the paired forms. -/
theorem topDualityEquiv_line {q l : ℕ} (h : q + l = n) (x : L.cohomology q)
    (y : moduleCohomology (HolomorphicForm.coefficientSheaf n (moduleDual L.moduleSheaf)) l) :
    topDualityEquiv E M (e.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun ℂ))
      L.moduleSheaf L.hasLocalFrames h x y =
      (-1 : ℂ) ^ q * L.serreCohomologyEquiv e h x (lineTopCohomologyEquiv E M e L l y) := by
  rw [topDualityEquiv_eq_serreDualityEquiv, serreDualityEquiv_line]
  congr 2
  change moduleCohomologyMap l (dualLineIso E M L).hom
      (moduleCohomologyMap l (HolomorphicForm.coefficientTopIso
        (coordinateBasis e) (moduleDual L.moduleSheaf)).hom y) =
    moduleCohomologyMap l ((HolomorphicForm.coefficientTopIso
      (coordinateBasis e) (moduleDual L.moduleSheaf)).hom ≫ (dualLineIso E M L).hom) y
  rw [moduleCohomologyMap_comp]

/-- On a compact Hausdorff complex manifold of dimension `n`, `topCohomologyEquiv` is `(-1)^n` times
`topDualityEquiv` after the section `s` is carried to top-form coefficients by the inverse of
`lineTopSectionsEquiv`. This is the case `q = n` of `topDualityEquiv_line`. -/
theorem topCohomologyEquiv_eq_topDuality (x : L.cohomology n)
    (s : (L.homLine (canonicalLine E M)).sections) :
    L.topCohomologyEquiv e x s = (-1 : ℂ) ^ n *
      topDualityEquiv E M (e.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun ℂ))
        L.moduleSheaf L.hasLocalFrames (Nat.add_zero n) x ((lineTopSectionsEquiv E M e L).symm s) := by
  have hj : lineTopCohomologyEquiv E M e L 0 ((lineTopSectionsEquiv E M e L).symm s) =
      (L.homLine (canonicalLine E M)).cohomologyZero.symm s := by
    apply (L.homLine (canonicalLine E M)).cohomologyZero.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (lineTopSectionsEquiv E M e L).apply_symm_apply s
  have hv := topDualityEquiv_line E M e L (Nat.add_zero n) x
    ((lineTopSectionsEquiv E M e L).symm s)
  rw [hj] at hv
  rw [hv]
  change L.serreCohomologyEquiv e (Nat.add_zero n) x
      ((L.homLine (canonicalLine E M)).cohomologyZero.symm s) = _
  simp only [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

end ComplexGeometry.SerreDuality
