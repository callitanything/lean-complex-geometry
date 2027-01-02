module

import ComplexGeometry.Algebra.IntersectionMatrix.PrimitiveIntersections
public import ComplexGeometry.Algebra.IntersectionMatrix.PrimitiveWeights
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import ComplexGeometry.Algebra.IntersectionMatrix.IntegralIntersection
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The diagonal and the integral kernel of a connected intersection matrix
-/

@[expose] public noncomputable section

open Function Matrix SimpleGraph

namespace ComplexGeometry

namespace IntersectionMatrix

variable {I : Type*} [Fintype I] {Q : Matrix I I ℤ} {w : I → ℕ}
  (hs : Q.IsSymm) (hw : ∀ i, 0 < w i) (hk : Q *ᵥ (fun i ↦ (w i : ℤ)) = 0)
  (ho : ∀ i j, i ≠ j → 0 ≤ Q i j) {G : SimpleGraph I} (hc : G.Connected)
  (ha : ∀ i j, G.Adj i j → 0 < Q i j)

include hs hw hk ho

theorem diagonal_nonpos (i : I) : Q i i ≤ 0 := by
  classical
  simpa only [mulVec_single_one,single_one_dotProduct,col,transpose_apply] using
    int_nonpos hs hw hk ho (Pi.single i 1)

include hc ha

theorem int_mulVec_eq_zero_iff (x : I → ℤ) :
    Q *ᵥ x = 0 ↔ ∃ k : ℤ, ∀ i, x i = k * (primitive w i : ℤ) := by
  let := hc.nonempty
  constructor
  · intro h
    exact (int_eq_zero_iff hs hw hk ho hc ha _).mp (by rw [h,dotProduct_zero])
  · rintro ⟨k,he⟩
    rw [show x = k • (fun i ↦ (primitive w i : ℤ)) from funext he,
      mulVec_smul,primitive_mulVec hw hk,smul_zero]

theorem diagonal_neg [Nontrivial I] (i : I) : Q i i < 0 := by
  classical
  apply (diagonal_nonpos hs hw hk ho i).lt_of_ne
  intro h
  have hz : Pi.single i 1 ⬝ᵥ Q *ᵥ Pi.single i 1 = 0 := by
    simpa only [mulVec_single_one,single_one_dotProduct,col,transpose_apply] using h
  obtain ⟨j,hj⟩ := exists_ne i
  have he := int_proportional hs hw hk ho hc ha hz i j
  simp [hj,(hw j).ne'] at he

end IntersectionMatrix

end ComplexGeometry
