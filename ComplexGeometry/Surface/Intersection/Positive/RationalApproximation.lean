module

public import Mathlib.Topology.Instances.Rat
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Passing from a positive real square to a positive integral square
-/

@[expose] public noncomputable section
open Set Filter TopologicalSpace Module
open scoped Topology
namespace ComplexGeometry.SurfaceAnalysis.IntegerModule
variable {I G : Type*} [Fintype I] [AddCommGroup G] [Module ℤ G]
variable (b : LinearMap.BilinForm ℤ G) (v : I → G)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 215000
set_option backward.isDefEq.respectTransparency false

def realSquare (x : I → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * x j * (b (v i) (v j) : ℝ)

theorem rational_square {x : I → ℝ} (h : 0 < realSquare b v x) :
    ∃ q : I → ℚ, 0 < realSquare b v (fun i ↦ q i) := by
  have hD : DenseRange (fun q : I → ℚ ↦ fun i ↦ (q i : ℝ)) :=
    DenseRange.piMap (f := fun _ : I ↦ fun r : ℚ ↦ (r : ℝ)) fun _ ↦ Rat.denseRange_cast
  have hc : Continuous (realSquare b v) := by
    unfold realSquare
    fun_prop
  obtain ⟨_,hy,q,rfl⟩ := mem_closure_iff.mp (hD x) _ (isOpen_lt continuous_const hc) h
  exact ⟨q,hy⟩

theorem common_denominator (q : I → ℚ) :
    ∃ (n : ℕ) (a : I → ℤ), 0 < n ∧ ∀ i, (a i : ℝ) = (n : ℝ) * q i := by
  classical
  let n := ∏ i, (q i).den
  have hn : 0 < n := Finset.prod_pos fun i _ ↦ (q i).den_pos
  have hd (i : I) : (q i).den ∣ n :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose g hg using hd
  refine ⟨n,fun i ↦ (g i : ℤ) * (q i).num,hn,fun i ↦ ?_⟩
  rw [hg i,Rat.cast_def]
  push_cast
  have hne : ((q i).den : ℝ) ≠ 0 := by exact_mod_cast (q i).den_ne_zero
  field_simp

theorem integer_square (a : I → ℤ) :
    (b (∑ i, a i • v i) (∑ i, a i • v i) : ℝ) = realSquare b v (fun i ↦ (a i : ℝ)) := by
  unfold realSquare
  rw [map_sum b, LinearMap.sum_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_id]
  ring

theorem integral_positive_of_real {x : I → ℝ} (h : 0 < realSquare b v x) :
    ∃ a : G, 0 < b a a := by
  obtain ⟨q,hq⟩ := rational_square b v h
  obtain ⟨n,a,hn,he⟩ := common_denominator q
  have eq : (b (∑ i, a i • v i) (∑ i, a i • v i) : ℝ) =
      (n : ℝ)^2 * realSquare b v (fun i ↦ q i) := by
    rw [integer_square]
    unfold realSquare
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [he]
    ring
  have h' := eq.symm ▸ (mul_pos (pow_pos (Nat.cast_pos (α := ℝ) |>.mpr hn) 2) hq)
  exact ⟨_,Int.cast_pos.mp h'⟩

end ComplexGeometry.SurfaceAnalysis.IntegerModule
