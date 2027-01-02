module

import ComplexGeometry.Sheaf.Period.EllipticCurve.PeriodPairClass
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass

/-!
# The real period subspace of holomorphic cohomology
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (X : Type) [TopologicalSpace X] [ChartedSpace E X]

/-- The image of real constant coefficients in the cohomology of
holomorphic functions, viewed as a real subspace. -/
def realPeriodImage (q : ℕ) : Submodule ℝ (holomorphicCohomology E X q) where
  carrier := range (constantHolomorphicClass E X Complex.ofRealHom.toAddMonoidHom q)
  zero_mem' := ⟨0,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,map_add _ _ _⟩
  smul_mem' := by
    rintro r _ ⟨x,rfl⟩
    let l := ((r • LinearMap.id : ℝ →ₗ[ℝ] ℝ).restrictScalars ℤ)
    have he : Complex.ofRealHom.toAddMonoidHom.comp l.toAddMonoidHom =
        (r : ℂ) • Complex.ofRealHom.toAddMonoidHom := by
      ext y
      change ((r * y : ℝ) : ℂ) = (r : ℂ) * (y : ℂ)
      rw [Complex.ofReal_mul]
    refine ⟨Sheaf.H.map (coefficient (TopCat.of X) l) q x,?_⟩
    rw [← constantHolomorphicClass_coeff,he,constantHolomorphicClass_smul]
    rfl

theorem mem_realPeriodImage_iff (q : ℕ) (y : holomorphicCohomology E X q) :
    y ∈ realPeriodImage E X q ↔
      ∃ x, constantHolomorphicClass E X Complex.ofRealHom.toAddMonoidHom q x = y :=
  Iff.rfl

theorem integralHolomorphicClass_mem_realPeriodImage (q : ℕ)
    (x : Hs (GX (TopCat.of X) ℤ) q) :
    integralHolomorphicClass E X q x ∈ realPeriodImage E X q := by
  let l := (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap
  have he : Complex.ofRealHom.toAddMonoidHom.comp l.toAddMonoidHom =
      (Int.castRingHom ℂ).toAddMonoidHom := by
    ext
    simp [l]
  refine ⟨Sheaf.H.map (coefficient (TopCat.of X) l) q x,?_⟩
  rw [← constantHolomorphicClass_coeff,he]

end ComplexGeometry
