module

public import ComplexGeometry.Algebra.AlternatingForm.SurfaceVector
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ComplexGeometry.Surface.Intersection.Twisted.Area

/-!
# A local complement with positive real determinant
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

variable {X ι : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (L : LineCocycle E X ι)
open Bundle TopologicalSpace

variable (e : E ≃ₗ[ℂ] ℂ × ℂ)

open scoped ComplexConjugate

/-- A continuous choice of complementary vector with positive real determinant. -/
def turn (v : E) : E := e.symm (-conj (e v).2, conj (e v).1)

theorem continuous_turn : Continuous (turn e) := by
  have he := e.toContinuousLinearEquiv.continuous
  exact e.symm.toContinuousLinearEquiv.continuous.comp
    (((Complex.continuous_conj.comp he.snd).neg).prodMk (Complex.continuous_conj.comp he.fst))

omit [FiniteDimensional ℂ E] in
theorem area_turn (v : E) :
    surfaceArea e v (turn e v) =
      ((Complex.normSq (e v).1 + Complex.normSq (e v).2 : ℝ) : ℂ) := by
  rw [surfaceArea_apply,turn,e.apply_symm_apply]
  simp [Complex.mul_conj,sub_neg_eq_add]

omit [FiniteDimensional ℂ E] in
theorem area_turn_pos {v : E} (hv : v ≠ 0) :
    0 < (surfaceArea e v (turn e v)).re := by
  rw [area_turn, Complex.ofReal_re]
  by_cases h : (e v).1 = 0
  · have hh : (e v).2 ≠ 0 := by
      intro hz
      exact hv (e.map_eq_zero_iff.mp (Prod.ext h hz))
    exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr hh)
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg _)

end ComplexGeometry.SurfaceIndex
