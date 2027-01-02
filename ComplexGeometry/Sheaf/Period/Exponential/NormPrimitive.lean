module
import ComplexGeometry.Sheaf.Period.Exponential.LocallyConstantPrimitive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ANNS.ChapterII.TopologicalComparisonCochains

/-! # A real Čech primitive from locally constant coefficient norms -/

public section
open Function Filter Set TopologicalSpace CategoryTheory Opposite
open scoped Topology
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
namespace ComplexGeometry

/-- If locally constant nonzero coefficients have prescribed exponential norm
changes, their logarithmic norms give a real Čech primitive. -/
theorem exists_real_primitive_of_norm_transitions {X : TopCat.{0}} {ι : Type}
    {U : ι → Opens X} (z : A (GX X ℝ) U 1) (c : ℝ) (hc : c ≠ 0)
    (f : ∀ i, U i → ℂ) (hf : ∀ i, IsLocallyConstant (f i))
    (hn : ∀ i x, f i x ≠ 0)
    (ht : ∀ (V : Opens X) (i j : ι) (hi : V ≤ U i) (hj : V ≤ U j) (x : V),
      ‖f j ⟨x.val,hj x.property⟩‖ =
        Real.exp ((edge (GX X ℝ).obj U z i j hi hj).val x * c) * ‖f i ⟨x.val,hi x.property⟩‖) :
    ∃ v : A (GX X ℝ) U 0, d (GX X ℝ) U 0 v = z := by
  apply exists_primitive_of_locallyConstant (fun i x ↦ Real.log ‖f i x‖ / c)
    (fun i ↦ (hf i).comp (fun w : ℂ ↦ Real.log ‖w‖ / c))
  intro V i j hi hj x
  rw [ht V i j hi hj x, Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr (hn i _)),
    Real.log_exp]
  field_simp
  ring

/-- Integer transitions with a positive multiplier different from one become a real
Čech coboundary when the local nonzero coefficients are locally constant. -/
theorem exists_real_primitive_of_integral_norm_transitions {X : TopCat.{0}} {ι : Type}
    {U : ι → Opens X} (z : A (GX X ℤ) U 1) (rho : ℝ) (hA : 0 < rho) (hA1 : rho ≠ 1)
    (f : ∀ i, U i → ℂ) (hf : ∀ i, IsLocallyConstant (f i))
    (hn : ∀ i x, f i x ≠ 0)
    (ht : ∀ (V : Opens X) (i j : ι) (hi : V ≤ U i) (hj : V ≤ U j) (x : V),
      ‖f j ⟨x.val,hj x.property⟩‖ =
        rho ^ (edge (GX X ℤ).obj U z i j hi hj).val x * ‖f i ⟨x.val,hi x.property⟩‖) :
    ∃ v : A (GX X ℝ) U 0,
      d (GX X ℝ) U 0 v = cm U (coefficient X (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap) 1 z := by
  let k := (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap
  let zR : A (GX X ℝ) U 1 := cm U (coefficient X k) 1 z
  have hc : Real.log rho ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hA hA1
  apply exists_real_primitive_of_norm_transitions zR (Real.log rho) hc f hf hn
  intro V i j hi hj x
  have he : edge (GX X ℝ).obj U zR i j hi hj =
      (coefficient X k).hom.app (op V) (edge (GX X ℤ).obj U z i j hi hj) := by
    unfold zR edge part
    rw [cm_apply]
    exact ConcreteCategory.congr_hom ((coefficient X k).hom.naturality (homOfLE _).op) _ |>.symm
  have hv : (edge (GX X ℝ).obj U zR i j hi hj).val x =
      ((edge (GX X ℤ).obj U z i j hi hj).val x : ℝ) := by
    rw [he]
    rfl
  have hr : Real.exp (((edge (GX X ℤ).obj U z i j hi hj).val x : ℝ) * Real.log rho) =
      rho ^ (edge (GX X ℤ).obj U z i j hi hj).val x := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hA, Real.rpow_intCast]
  rw [ht V i j hi hj x, hv, hr]

end ComplexGeometry
