module

public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Manifold.Quotient.CommonQuotient
import ComplexGeometry.Algebra.Lattice.Complex.ProductLattice
import ComplexGeometry.Torus.TranslationProjection

/-!
# Recognizing a complex torus from two lattices and real-linear skew periods
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

theorem isComplexTorus_of_skew_periods {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
    (j : E ≃L[ℂ] ℂ × ℂ) (B F : Submodule ℤ ℂ)
    [DiscreteTopology B] [DiscreteTopology F] [IsZLattice ℝ B] [IsZLattice ℝ F]
    (L : ℂ →L[ℝ] ℂ) {p : E → Y} (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p)
    (hs : Surjective p) (he : ∀ x y, p x = p y ↔
      (j x).1 - (j y).1 ∈ B ∧ (j x).2 - (j y).2 - L ((j x).1 - (j y).1) ∈ F) :
    IsComplexTorus E Y := by
  classical
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let : DiscreteTopology (B.prod F) := discrete_product_lattice B F
  let : IsZLattice ℝ (B.prod F) := isZLattice_prod B F
  let shear : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
    { toFun := fun v ↦ (v.1, v.2 - L v.1)
      invFun := fun v ↦ (v.1, v.2 + L v.1)
      left_inv := by intro v; ext <;> simp
      right_inv := by intro v; ext <;> simp
      map_add' := by intro u v; ext <;> simp [map_add, sub_add_sub_comm]
      map_smul' := by
        intro c v
        ext <;> simp [smul_sub]
        simpa only [Complex.real_smul] using L.map_smul c v.1
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let jr : E ≃L[ℝ] (ℂ × ℂ) :=
    { toLinearEquiv := j.toLinearEquiv.restrictScalars ℝ
      continuous_toFun := j.continuous
      continuous_invFun := j.symm.continuous }
  let e : E ≃L[ℝ] (ℂ × ℂ) := jr.trans shear
  let P := ZLattice.comap ℝ (B.prod F) e.toLinearMap
  let : DiscreteTopology P := inferInstance
  let : IsZLattice ℝ P := inferInstance
  have hP (x y : E) : x - y ∈ P ↔ p x = p y := by
    rw [he x y]
    change (e (x - y)).1 ∈ B ∧ (e (x - y)).2 ∈ F ↔ _
    change (j (x - y)).1 ∈ B ∧ ((j (x - y)).2 - L (j (x - y)).1) ∈ F ↔ _
    simp only [map_sub, Prod.fst_sub, Prod.snd_sub]
  obtain ⟨u, hu⟩ := exists_diffeomorph_of_same_fibers
    (isLocalDiffeomorph_translationProjection P) Quotient.mk_surjective hp hs
    (fun x y ↦ (translationProjection_eq_iff P).trans (hP x y))
  exact ⟨P, inferInstance, inferInstance, ⟨u⟩⟩

end ComplexGeometry
