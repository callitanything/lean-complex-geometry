module

public import ComplexGeometry.Analysis.Dolbeault.ExteriorComparison
public import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
public import Mathlib.LinearAlgebra.Pi
public import ComplexGeometry.Analysis.Dolbeault.SymbolParity

/-! # Comparison of the exterior and Clifford parity gradings -/

@[expose] public noncomputable section

open ANNS.ChapterIII ComplexTangent ExteriorAlgebra
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.FiberHodge
open scoped Classical TensorProduct

namespace ComplexGeometry.DolbeaultSymbol

variable {n r : ℕ}

/-- The image of the Clifford parity subspace under the antiholomorphic embedding. -/
def cliffordParityImage (n : ℕ) (b : ZMod 2) : Submodule ℂ (Alg n) :=
  (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (Euclidean n)) b).map
    (antiExterior n).toLinearMap

private theorem parity_cast_iff (q : ℕ) (b : ZMod 2) :
    (q : ZMod 2) = b ↔ q % 2 = b.val := by
  constructor
  · intro h
    have := congrArg ZMod.val h
    simpa only [ZMod.val_natCast] using this
  · intro h
    have : ((q % 2 : ℕ) : ZMod 2) = (b.val : ZMod 2) := congrArg Nat.cast h
    simpa using this

/-- Homogeneous elements in a given parity map into the Clifford parity image. -/
theorem degree_mem_cliffordParityImage (b : ZMod 2) {q : ℕ}
    (hq : q % 2 = b.val) {w : Alg n} (hw : ofType 0 q w) :
    w ∈ cliffordParityImage n b := by
  obtain ⟨x, rfl⟩ := antiDegree_range.mpr hw
  refine ⟨x.val, ?_, rfl⟩
  apply Submodule.mem_iSup_of_mem ⟨q, (parity_cast_iff q b).mpr hq⟩
  exact x.property

/-- Every component of an element of the parity span comes from Clifford parity. -/
theorem paritySpace_component (b : ZMod 2) {v : Fin r → Alg n}
    (hv : v ∈ paritySpace n r b) (j : Fin r) : v j ∈ cliffordParityImage n b := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨q,hq,ht⟩ := hv
    exact degree_mem_cliffordParityImage b hq (ht j)
  | zero => exact Submodule.zero_mem _
  | add x y hx hy ihx ihy => exact Submodule.add_mem _ ihx ihy
  | smul c x hx ih => exact Submodule.smul_mem _ c ih

private theorem single_mem_parity (b : ZMod 2) (j : Fin r)
    (x : ExteriorAlgebra ℂ (Euclidean n))
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (Euclidean n)) b) :
    Pi.single j (antiExterior n x) ∈ paritySpace n r b := by
  change x ∈ ⨆ q : {k : ℕ // (k : ZMod 2) = b},
    (LinearMap.range (ExteriorAlgebra.ι ℂ : Euclidean n →ₗ[ℂ] ExteriorAlgebra ℂ (Euclidean n))) ^ q.val at hx
  refine Submodule.iSup_induction _ (motive := fun y ↦ Pi.single j (antiExterior n y) ∈ paritySpace n r b) hx ?_ ?_ ?_
  · intro q x hx
    apply mem_paritySpace b ((parity_cast_iff q.val b).mp q.property)
    intro k
    by_cases h : k = j
    · subst k
      simpa [antiDegree] using antiDegree_type (⟨x, hx⟩ : ⋀[ℂ]^q.val (Euclidean n))
    · simp [h, type_zero]
  · simp
  · intro x y hx hy
    simpa [map_add, Pi.single_add] using Submodule.add_mem (paritySpace n r b) hx hy

/-- Clifford parity and coefficientwise antiholomorphic parity agree. -/
theorem paritySpace_iff_components (b : ZMod 2) (v : Fin r → Alg n) :
    v ∈ paritySpace n r b ↔ ∀ j, v j ∈ cliffordParityImage n b := by
  constructor
  · intro h j
    exact paritySpace_component b h j
  · intro h
    rw [← Finset.univ_sum_single v]
    apply Submodule.sum_mem
    intro j _
    obtain ⟨x,hx,he⟩ := h j
    rw [← he]
    exact single_mem_parity b j x hx

/-- Exterior multiplication minus Hermitian contraction is the local symbol
under the antiholomorphic embedding. -/
theorem antiExterior_clifford_symbol (v : Euclidean n)
    (x : ExteriorAlgebra ℂ (Euclidean n)) :
    antiExterior n (ι ℂ v * x -
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Euclidean n))) (innerₛₗ ℂ v) x) =
      (symbolPlus .anti ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)) v) -
        symbolMinus .anti ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)) v)) (antiExterior n x) := by
  rw [map_sub, antiExterior_wedge, antiExterior_contract_inner, LinearMap.sub_apply]

end ComplexGeometry.DolbeaultSymbol
