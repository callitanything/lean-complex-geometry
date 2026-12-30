module

public import ComplexGeometry.Analysis.Dolbeault.ParityCoordinates
public import ComplexGeometry.Analysis.Dolbeault.ProductCore
public import ANNS.ChapterIII.DisplayCocycle

/-! # Simultaneous coefficient-frame and exterior-coordinate changes

The coefficient matrix and the tangent change may both be rectangular.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Matrix Complex ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.Bidegree.WithFrame ANNS.ChapterIII.Bidegree.WithFrame.Connection
open ANNS.ChapterIII.OneOne
open ComplexGeometry.DolCoordinates ComplexGeometry.DolParityCoordinates
open scoped Classical ComplexConjugate Matrix

namespace ComplexGeometry.DolParityTransition

variable {n m r s : ℕ}

/-- Pull back the exterior factors and change all coefficient columns. -/
def columnPull (C : Matrix (Fin s) (Fin r) ℂ)
    (J : Matrix (Fin n) (Fin m) ℂ) :
    (Fin r → Alg n) →ₗ[ℂ] (Fin s → Alg m) where
  toFun v i := ∑ j, C i j • back J (v j)
  map_add' v w := by
    funext i
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, map_smul, smul_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [RingHom.id_apply]
    rw [mul_comm]

/-- The simultaneous change preserves each exterior bidegree. -/
theorem columnPull_typed (C : Matrix (Fin s) (Fin r) ℂ)
    (J : Matrix (Fin n) (Fin m) ℂ) {p q : ℕ} {v : Fin r → Alg n}
    (hv : ∀ j, ofType p q (v j)) :
    ∀ i, ofType p q (columnPull C J v i) := by
  intro i
  change ofType p q (∑ j, C i j • back J (v j))
  apply Finset.sum_induction
  · intro a b ha hb
    exact type_add ha hb
  · exact type_zero
  · intro j _
    exact type_smul _ (back_type J (hv j))

/-- Coefficient and exterior changes preserve both parity subspaces. -/
theorem columnPull_parity (C : Matrix (Fin s) (Fin r) ℂ)
    (J : Matrix (Fin n) (Fin m) ℂ) {δ : ℕ} {v : Fin r → Alg n}
    (hv : v ∈ DolbeaultSymbol.parityNat n r δ) :
    columnPull C J v ∈ DolbeaultSymbol.parityNat m s δ := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨q, hq, ht⟩ := hv
      apply Submodule.subset_span
      exact ⟨q, hq, columnPull_typed C J ht⟩
  | zero => simp
  | add a b ha hb iha ihb => simpa using Submodule.add_mem _ iha ihb
  | smul c a ha iha => simpa using Submodule.smul_mem _ c iha


variable {k t : ℕ}

/-- Simultaneous changes compose contravariantly in the exterior factor. -/
theorem columnPull_comp (C : Matrix (Fin s) (Fin r) ℂ)
    (D : Matrix (Fin t) (Fin s) ℂ)
    (J : Matrix (Fin n) (Fin m) ℂ) (K : Matrix (Fin m) (Fin k) ℂ)
    (v : Fin r → Alg n) :
    columnPull D K (columnPull C J v) = columnPull (D * C) (J * K) v := by
  funext i
  change (∑ a, D i a • back K (∑ j, C a j • back J (v j))) =
    ∑ j, (∑ a, D i a * C a j) • back (J * K) (v j)
  simp only [map_sum, map_smul, Finset.smul_sum, Finset.sum_smul,
    smul_smul, back_mul]
  exact Finset.sum_comm

/-- Identity changes leave all columns fixed. -/
theorem columnPull_one (v : Fin r → Alg n) :
    columnPull (1 : Matrix (Fin r) (Fin r) ℂ) (1 : Mat n) v = v := by
  funext i
  simp [columnPull, back_one, Matrix.one_apply]

/-- The identity coefficient matrix recovers the existing columnwise pullback. -/
theorem columnPull_oneCoeff (J : Mat n) (v : Fin r → Alg n) :
    columnPull (1 : Matrix (Fin r) (Fin r) ℂ) J v = backColumns J v := by
  funext i
  simp [columnPull, backColumns, Matrix.one_apply]

/-- Invertible coefficient and tangent changes give an actual column isomorphism. -/
def columnPullEquiv (C : Matrix (Fin r) (Fin r) ℂ) (J : Mat n)
    (hC : IsUnit C) (hJ : IsUnit J) : (Fin r → Alg n) ≃ₗ[ℂ] (Fin r → Alg n) where
  toLinearMap := columnPull C J
  invFun := columnPull C⁻¹ J⁻¹
  left_inv v := by
    change columnPull C⁻¹ J⁻¹ (columnPull C J v) = v
    rw [columnPull_comp, Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det _).mp hC),
      Matrix.mul_nonsing_inv J ((Matrix.isUnit_iff_isUnit_det _).mp hJ), columnPull_one]
  right_inv v := by
    change columnPull C J (columnPull C⁻¹ J⁻¹ v) = v
    rw [columnPull_comp, Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det _).mp hC),
      Matrix.nonsing_inv_mul J ((Matrix.isUnit_iff_isUnit_det _).mp hJ), columnPull_one]

/-- An invertible change restricts to an equivalence on either parity. -/
def parityColumnEquiv (C : Matrix (Fin r) (Fin r) ℂ) (J : Mat n)
    (hC : IsUnit C) (hJ : IsUnit J) (δ : ℕ) :
    DolbeaultSymbol.parityNat n r δ ≃ₗ[ℂ] DolbeaultSymbol.parityNat n r δ where
  toFun v := ⟨columnPull C J v.val, columnPull_parity C J v.property⟩
  invFun v := ⟨columnPull C⁻¹ J⁻¹ v.val, columnPull_parity C⁻¹ J⁻¹ v.property⟩
  left_inv v := Subtype.ext ((columnPullEquiv C J hC hJ).left_inv v.val)
  right_inv v := Subtype.ext ((columnPullEquiv C J hC hJ).right_inv v.val)
  map_add' v w := Subtype.ext (map_add (columnPull C J) v.val w.val)
  map_smul' c v := Subtype.ext (map_smul (columnPull C J) c v.val)

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r}

/-- The coefficient-frame matrix reads a source-frame vector in the target frame. -/
def displayCoefficientMatrix (a b : P.Display) (x : X) : Matrix (Fin r) (Fin r) ℂ :=
  fun i j ↦ a.coefficient b i j x

/-- The derivative reads target-chart tangent coordinates in the source chart. -/
def displayJacobian (a b : P.Display) (x : X) : Matrix (Fin b.dim) (Fin a.dim) ℂ :=
  Jacobian.hol (a.coords b) (a.e x)

/-- The coefficient transition is the identity in one frame. -/
theorem displayCoefficientMatrix_self (a : P.Display) (x : X) (ha : x ∈ a.base) :
    displayCoefficientMatrix a a x = 1 := by
  ext i j
  simp [displayCoefficientMatrix, Display.coefficient,
    a.frame.read_write (a.valid ha), Matrix.one_apply, Pi.single_apply]

/-- Coefficient transitions compose in the direction of coordinate reading. -/
theorem displayCoefficientMatrix_comp (a b c : P.Display) (x : X)
    (hb : x ∈ b.base) :
    displayCoefficientMatrix a b x * displayCoefficientMatrix b c x =
      displayCoefficientMatrix a c x := by
  ext i j
  exact (a.coefficient_comp b c hb i j).symm

/-- Frame transitions are invertible on the overlap, including rank zero. -/
theorem displayCoefficientMatrix_isUnit (a b : P.Display) (x : X)
    (ha : x ∈ a.base) (hb : x ∈ b.base) :
    IsUnit (displayCoefficientMatrix a b x) := by
  apply IsUnit.of_mul_eq_one (displayCoefficientMatrix b a x)
  rw [displayCoefficientMatrix_comp a b a x hb, displayCoefficientMatrix_self a x ha]

/-- The exterior Jacobian is the identity in one display. -/
theorem displayJacobian_self (a : P.Display) (x : X) (ha : x ∈ a.base) :
    displayJacobian a a x = 1 := a.coords_self ha

/-- Holomorphic Jacobians compose on the triple overlap. -/
theorem displayJacobian_comp (a b c : P.Display) (x : X)
    (ha : x ∈ a.base) (hb : x ∈ b.base) (hc : x ∈ c.base) :
    displayJacobian b c x * displayJacobian a b x = displayJacobian a c x := by
  exact (Tangent.jacobian_cocycle a.admitted b.admitted c.admitted
    (a.source ha) (b.source hb) (c.source hc)).symm

/-- The simultaneous exterior and coefficient transformation between displays. -/
def displayColumnPull (a b : P.Display) (x : X) :
    (Fin r → Alg b.dim) →ₗ[ℂ] (Fin r → Alg a.dim) :=
  columnPull (displayCoefficientMatrix a b x) (displayJacobian a b x)

/-- The actual simultaneous change is the identity in one display. -/
theorem displayColumnPull_self (a : P.Display) (x : X) (ha : x ∈ a.base)
    (v : Fin r → Alg a.dim) : displayColumnPull a a x v = v := by
  rw [displayColumnPull, displayCoefficientMatrix_self a x ha,
    displayJacobian_self a x ha, columnPull_one]

/-- Actual simultaneous changes satisfy the cocycle on triple overlaps. -/
theorem displayColumnPull_comp (a b c : P.Display) (x : X)
    (ha : x ∈ a.base) (hb : x ∈ b.base) (hc : x ∈ c.base)
    (v : Fin r → Alg c.dim) :
    displayColumnPull a b x (displayColumnPull b c x v) = displayColumnPull a c x v := by
  change columnPull _ _ (columnPull _ _ v) = columnPull _ _ v
  rw [columnPull_comp, displayCoefficientMatrix_comp a b c x hb,
    displayJacobian_comp a b c x ha hb hc]

/-- The actual transition of forms is the simultaneous coefficient and
exterior-coordinate change, with the Jacobian in the pullback direction. -/
theorem vector_transition (a b : P.Display) (x : X)
    (ha : x ∈ a.base) (hb : x ∈ b.base) (q : ℕ)
    (w : Slot b.dim r 0 q → ℂ) :
    vector (DolCoordinates.transition a b x 0 q w) =
      displayColumnPull a b x (vector w) := by
  have ht := DolCoordinates.transition_apply a b x ha hb hb (constantForm b 0 q w)
  rw [eval_constant b x hb] at ht
  rw [ht, eval_expand a x ha hb]
  funext i
  rw [Form.point_change (constantForm b 0 q w) a b ha hb hb i]
  change _ = ∑ j, a.coefficient b i j x •
    back (Jacobian.hol (a.coords b) (a.e x)) (vector w j)
  apply Finset.sum_congr rfl
  intro j _
  rw [point_constant b x hb]

variable (b : A.Pure n)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The Jacobian of overlapping fixed displays is invertible. -/
theorem fixedDisplayJacobian_isUnit (i j x : X)
    (hi : x ∈ (fixedDisplay b P i).base) (hj : x ∈ (fixedDisplay b P j).base) :
    IsUnit (show Mat n from displayJacobian (fixedDisplay b P i) (fixedDisplay b P j) x) := by
  apply IsUnit.of_mul_eq_one
    (show Mat n from displayJacobian (fixedDisplay b P j) (fixedDisplay b P i) x)
  rw [displayJacobian_comp (fixedDisplay b P j) (fixedDisplay b P i)
    (fixedDisplay b P j) x hj hi hj,
    displayJacobian_self (fixedDisplay b P j) x hj]

set_option backward.isDefEq.respectTransparency false in
/-- In fixed displays, the componentwise product transition agrees with
simultaneous coefficient and exterior change on the parity column model. -/
theorem parityCoordinates_transition {δ : ℕ} (hδ : δ < 2)
    (i j x : X) (hi : x ∈ (fixedDisplay b P i).base)
    (hj : x ∈ (fixedDisplay b P j).base) (w : Model n r δ) :
    (parityCoordinates hδ (productTransition b P 0 (degree δ) i j x w)).val =
      columnPull (fun k l ↦ (fixedDisplay b P i).coefficient (fixedDisplay b P j) k l x)
        (Jacobian.hol ((fixedDisplay b P i).coords (fixedDisplay b P j))
          ((fixedDisplay b P i).e x)) (parityCoordinates hδ w).val := by
  rw [parityCoordinates_apply, parityCoordinates_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [productTransition_apply]
  exact vector_transition (fixedDisplay b P i) (fixedDisplay b P j) x hi hj
    (degree δ k) (w k)

/-- The pointwise parity isomorphism from display `j` to display `i`. -/
def fixedDisplayParityEquiv (i j x : X)
    (hi : x ∈ (fixedDisplay b P i).base) (hj : x ∈ (fixedDisplay b P j).base)
    (δ : ℕ) : DolbeaultSymbol.parityNat n r δ ≃ₗ[ℂ] DolbeaultSymbol.parityNat n r δ :=
  parityColumnEquiv (displayCoefficientMatrix (fixedDisplay b P i) (fixedDisplay b P j) x)
    (displayJacobian (fixedDisplay b P i) (fixedDisplay b P j) x)
    (displayCoefficientMatrix_isUnit (fixedDisplay b P i) (fixedDisplay b P j) x hi hj)
    (fixedDisplayJacobian_isUnit b i j x hi hj) δ

set_option backward.isDefEq.respectTransparency false in
/-- The existing product transition and the actual parity isomorphism agree. -/
theorem parityCoordinates_transition_equiv {δ : ℕ} (hδ : δ < 2)
    (i j x : X) (hi : x ∈ (fixedDisplay b P i).base)
    (hj : x ∈ (fixedDisplay b P j).base) (w : Model n r δ) :
    parityCoordinates hδ (productTransition b P 0 (degree δ) i j x w) =
      fixedDisplayParityEquiv b i j x hi hj δ (parityCoordinates hδ w) := by
  apply Subtype.ext
  exact parityCoordinates_transition b hδ i j x hi hj w

end ComplexGeometry.DolParityTransition
