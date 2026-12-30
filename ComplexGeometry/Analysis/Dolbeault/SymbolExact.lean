module

public import ANNS.ChapterIII.HodgeRealSymbol
public import ANNS.ChapterIII.HighestDegreeSlots
public import ANNS.ChapterIII.TypedPairStar

/-!
# Exactness of the pointwise Dolbeault symbol

The coefficient family is indexed by a finite frame; each component is an
actual exterior-algebra element of the specified bidegree. The contracting
homotopy uses a nonzero coordinate of the antiholomorphic covector.
`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.principal_real`
identifies this exterior map with the local principal symbol.
`normal_adjoint_symbol` gives minus contraction in a normal coframe.
-/

@[expose] public noncomputable section

open ANNS.ChapterIII ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.Bidegree.WithFrame.Connection
open ANNS.ChapterIII.Bidegree.WithFrame.Connection.Radial
open ExteriorAlgebra OneOne
open scoped Classical ComplexConjugate TensorProduct

namespace ComplexGeometry.DolbeaultSymbol

variable {n r p q : ℕ}

/-- The principal exterior symbol is multiplication by the actual covector. -/
theorem plus_eq_mul (a : H n) (v : Alg n) :
    symbolPlus .anti a v = gen .anti a * v := by
  rw [symbolPlus_apply, gen_sum, Finset.sum_mul]
  simp only [smul_mul_assoc]

/-- The antiholomorphic symbol raises the antiholomorphic degree by one. -/
theorem plus_type (a : H n) {v : Alg n} (hv : ofType p q v) :
    ofType p (q + 1) (symbolPlus .anti a v) := by
  rw [plus_eq_mul]
  have ha : ofType 0 1 (gen .anti a) := by
    have h := pure_mem (1 : ℂ) (0 : Fin 0 → H n)
      (Fin.cons a (0 : Fin 0 → H n))
    have hw : word .anti (Fin.cons a (0 : Fin 0 → H n)) = gen .anti a := by
      rw [word_succ, word_zero, mul_one]
    simpa only [ofType, word_zero, one_mul, hw] using h
  simpa [Nat.add_comm] using product_type ha hv

/-- Contraction lowers the antiholomorphic degree by one. -/
theorem minus_type (a : H n) {v : Alg n} (hv : ofType p (q + 1) v) :
    ofType p q (symbolMinus .anti a v) := by
  simp only [symbolMinus, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_induction _ _ (fun x y hx hy ↦ type_add hx hy) type_zero
  intro i _
  apply type_smul
  exact ca_type i hv

/-- The symbol is a differential. -/
theorem plus_square (a : H n) (v : Alg n) :
    symbolPlus .anti a (symbolPlus .anti a v) = 0 := by
  rw [plus_eq_mul, plus_eq_mul, ← mul_assoc, gen, ι_sq_zero, zero_mul]

/-- Contraction by a fixed covector also squares to zero. -/
theorem minus_square (a : H n) (v : Alg n) :
    symbolMinus .anti a (symbolMinus .anti a v) = 0 := by
  apply gram_ext
  intro w
  rw [(adjoint_symbol .anti a).symm, (adjoint_symbol .anti a).symm,
    plus_square, gram_zero']
  exact (gram_zero w).symm

/-- In the real differential convention the adjoint symbol is minus
contraction, so the square of wedge minus contraction has a negative sign. -/
theorem wedge_sub_contraction_square (a : H n) (v : Alg n) :
    (symbolPlus .anti a - symbolMinus .anti a)
      ((symbolPlus .anti a - symbolMinus .anti a) v) =
      -((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ) • v := by
  simp only [LinearMap.sub_apply, map_sub, plus_square, minus_square, sub_zero, zero_sub]
  rw [sub_eq_add_neg, ← neg_add, symbol_anticommute]
  rw [neg_smul, Complex.coe_smul]
  rfl

/-- The inverse of wedge minus contraction, at a nonzero covector. -/
theorem wedge_sub_contraction_inverse (a : H n)
    (ha : (∑ i, ‖a i‖ ^ 2 : ℝ) ≠ 0) (v : Alg n) :
    (symbolPlus .anti a - symbolMinus .anti a)
      (-((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ)⁻¹ •
        ((symbolPlus .anti a - symbolMinus .anti a) v)) = v := by
  rw [map_smul, wedge_sub_contraction_square, smul_smul]
  have h : ((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha
  rw [neg_mul_neg, inv_mul_cancel₀ h, one_smul]

/-- A closed element of positive antiholomorphic degree has a primitive of
one lower degree, given explicitly by contraction at a nonzero coordinate. -/
theorem exact_at_succ (a : H n) (i : Fin n) (hi : a i ≠ 0)
    {v : Alg n} (hv : ofType p (q + 1) v) (hc : symbolPlus .anti a v = 0) :
    ∃ w : Alg n, ofType p q w ∧ symbolPlus .anti a w = v := by
  refine ⟨(a i)⁻¹ • ca i v, type_smul _ (ca_type i hv), ?_⟩
  have h := insert_symbol .anti a i v
  rw [hc, map_zero] at h
  change 0 = a i • v - symbolPlus .anti a (ca i v) at h
  have he : symbolPlus .anti a (ca i v) = a i • v := (sub_eq_zero.mp h.symm).symm
  rw [map_smul, he, smul_smul, inv_mul_cancel₀ hi, one_smul]

/-- The degree-zero antiholomorphic contraction vanishes. -/
theorem ca_zero (i : Fin n) {v : Alg n} (hv : ofType p 0 v) : ca i v = 0 := by
  refine type_induction (fun w ↦ ca i w = 0) ?_ (map_zero _) ?_ ?_ hv
  · intro J K
    rw [blade, ← monomial_basis, indexed, ca_through, letters_nil, ca, insert_one, mul_zero, smul_zero]
  · intro x y hx hy
    rw [map_add, hx, hy, add_zero]
  · intro c x hx
    rw [map_smul, hx, smul_zero]

/-- At degree zero the symbol is injective. -/
theorem injective_zero (a : H n) (i : Fin n) (hi : a i ≠ 0)
    {v : Alg n} (hv : ofType p 0 v) (hc : symbolPlus .anti a v = 0) : v = 0 := by
  have h := insert_symbol .anti a i v
  rw [hc, map_zero] at h
  change 0 = a i • v - symbolPlus .anti a (ca i v) at h
  rw [ca_zero i hv, map_zero, sub_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left hi

/-- Exactness is componentwise in an arbitrary finite coefficient frame. -/
theorem coefficient_exact (a : H n) (i : Fin n) (hi : a i ≠ 0)
    (v : Fin r → Alg n) (hv : ∀ j, ofType 0 (q + 1) (v j))
    (hc : ∀ j, symbolPlus .anti a (v j) = 0) :
    ∃ w : Fin r → Alg n, (∀ j, ofType 0 q (w j)) ∧
      ∀ j, symbolPlus .anti a (w j) = v j := by
  choose w hw he using fun j ↦ exact_at_succ a i hi (hv j) (hc j)
  exact ⟨w, hw, he⟩

/-- The image in degree `q + 1` is precisely the kernel of the next symbol. -/
theorem coefficient_kernel_iff (a : H n) (i : Fin n) (hi : a i ≠ 0)
    (v : Fin r → Alg n) (hv : ∀ j, ofType 0 (q + 1) (v j)) :
    (∀ j, symbolPlus .anti a (v j) = 0) ↔
      ∃ w : Fin r → Alg n, (∀ j, ofType 0 q (w j)) ∧
        ∀ j, symbolPlus .anti a (w j) = v j := by
  constructor
  · exact coefficient_exact a i hi v hv
  · rintro ⟨w, hw, he⟩ j
    rw [← he j, plus_square]

/-- The symbol is injective in degree zero, including rank zero. -/
theorem coefficient_injective_zero (a : H n) (i : Fin n) (hi : a i ≠ 0)
    (v : Fin r → Alg n) (hv : ∀ j, ofType 0 0 (v j))
    (hc : ∀ j, symbolPlus .anti a (v j) = 0) : v = 0 := by
  funext j
  exact injective_zero a i hi (hv j) (hc j)

/-- Nonzero real differentials have a nonzero antiholomorphic component. -/
theorem real_exists_coordinate {φ : H n → ℝ} {z : H n}
    (hd : DifferentiableAt ℝ φ z) (hne : fderiv ℝ φ z ≠ 0) :
    ∃ i : Fin n, dualSide .anti 1 φ z i ≠ 0 := by
  have hp := real_symbol_positive (B := (1 : Mat n)) isUnit_one hd hne
  by_contra h
  push Not at h
  simp [h] at hp

/-- Exactness for the actual antiholomorphic symbol of a real differential. -/
theorem real_coefficient_exact {φ : H n → ℝ} {z : H n}
    (hd : DifferentiableAt ℝ φ z) (hne : fderiv ℝ φ z ≠ 0)
    (v : Fin r → Alg n) (hv : ∀ j, ofType 0 (q + 1) (v j))
    (hc : ∀ j, symbolPlus .anti (dualSide .anti 1 φ z) (v j) = 0) :
    ∃ w : Fin r → Alg n, (∀ j, ofType 0 q (w j)) ∧
      ∀ j, symbolPlus .anti (dualSide .anti 1 φ z) (w j) = v j := by
  obtain ⟨i, hi⟩ := real_exists_coordinate hd hne
  exact coefficient_exact _ i hi v hv hc

/-- The first symbol of a nonzero real differential is injective. -/
theorem real_coefficient_injective_zero {φ : H n → ℝ} {z : H n}
    (hd : DifferentiableAt ℝ φ z) (hne : fderiv ℝ φ z ≠ 0)
    (v : Fin r → Alg n) (hv : ∀ j, ofType 0 0 (v j))
    (hc : ∀ j, symbolPlus .anti (dualSide .anti 1 φ z) (v j) = 0) : v = 0 := by
  obtain ⟨i, hi⟩ := real_exists_coordinate hd hne
  exact coefficient_injective_zero _ i hi v hv hc

/-- The real symbol has kernel equal to image in each positive degree. -/
theorem real_coefficient_kernel_iff {φ : H n → ℝ} {z : H n}
    (hd : DifferentiableAt ℝ φ z) (hne : fderiv ℝ φ z ≠ 0)
    (v : Fin r → Alg n) (hv : ∀ j, ofType 0 (q + 1) (v j)) :
    (∀ j, symbolPlus .anti (dualSide .anti 1 φ z) (v j) = 0) ↔
      ∃ w : Fin r → Alg n, (∀ j, ofType 0 q (w j)) ∧
        ∀ j, symbolPlus .anti (dualSide .anti 1 φ z) (w j) = v j := by
  obtain ⟨i, hi⟩ := real_exists_coordinate hd hne
  exact coefficient_kernel_iff _ i hi v hv

/-- Explicit inverse of the real symbol in normal coordinates. -/
theorem real_wedge_sub_contraction_inverse {φ : H n → ℝ} {z : H n}
    (hd : DifferentiableAt ℝ φ z) (hne : fderiv ℝ φ z ≠ 0) (v : Alg n) :
    let a := dualSide .anti 1 φ z
    (symbolPlus .anti a - symbolMinus .anti a)
      (-((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ)⁻¹ •
        ((symbolPlus .anti a - symbolMinus .anti a) v)) = v := by
  exact wedge_sub_contraction_inverse _
    (ne_of_gt (real_symbol_positive (B := (1 : Mat n)) isUnit_one hd hne)) v

/-- A nonzero continuous real-linear covector gives exact symbol sequences. -/
theorem realLinear_coefficient_exact (ξ : H n →L[ℝ] ℝ) (hξ : ξ ≠ 0) (z : H n)
    (v : Fin r → Alg n) (hv : ∀ j, ofType 0 (q + 1) (v j))
    (hc : ∀ j, symbolPlus .anti (dualSide .anti 1 ξ z) (v j) = 0) :
    ∃ w : Fin r → Alg n, (∀ j, ofType 0 q (w j)) ∧
      ∀ j, symbolPlus .anti (dualSide .anti 1 ξ z) (w j) = v j := by
  apply real_coefficient_exact ξ.differentiableAt _ v hv hc
  simpa only [ContinuousLinearMap.fderiv] using hξ

end ComplexGeometry.DolbeaultSymbol
