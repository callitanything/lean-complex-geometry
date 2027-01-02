module

import ComplexGeometry.Analysis.Dolbeault.SymbolExact
public import ANNS.ChapterIII.MixedWedgeSymbol

/-!
# Parity of the Dolbeault symbol

The two spaces are spans of coefficient families of antiholomorphic forms
of even and odd degree. The pointwise symbol exchanges these spaces.
-/

@[expose] public noncomputable section

open ANNS.ChapterIII ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.OneOne
open ANNS.ChapterIII.Bidegree.WithFrame.Connection.Radial
open scoped Classical ComplexConjugate TensorProduct

namespace ComplexGeometry.DolbeaultSymbol

variable {n r : ℕ}

/-- The span of coefficient families in degrees of the given parity. -/
def parityNat (n r b : ℕ) : Submodule ℂ (Fin r → Alg n) :=
  Submodule.span ℂ {v | ∃ q : ℕ, q % 2 = b ∧ ∀ j, ofType 0 q (v j)}

/-- The coefficient-valued span in the specified class modulo two. -/
def paritySpace (n r : ℕ) (b : ZMod 2) : Submodule ℂ (Fin r → Alg n) :=
  parityNat n r b.val

/-- A homogeneous coefficient family belongs to its parity span. -/
theorem mem_paritySpace (b : ZMod 2) {q : ℕ} (hq : q % 2 = b.val)
    {v : Fin r → Alg n} (hv : ∀ j, ofType 0 q (v j)) :
    v ∈ paritySpace n r b :=
  Submodule.subset_span ⟨q, hq, hv⟩

/-- Wedge minus contraction in each coefficient. -/
def parityOperator (a : H n) : Module.End ℂ (Fin r → Alg n) :=
  LinearMap.pi fun j ↦ (symbolPlus .anti a - symbolMinus .anti a).comp (LinearMap.proj j)

private theorem minus_zero (a : H n) {v : Alg n} (hv : ofType 0 0 v) :
    symbolMinus .anti a v = 0 := by
  simp only [symbolMinus, LinearMap.sum_apply, LinearMap.smul_apply]
  apply Finset.sum_eq_zero
  intro i _
  change _ • ca i v = 0
  rw [ca_zero i hv, smul_zero]

private theorem operator_generator (a : H n) {b q : ℕ} (hb : b < 2)
    (hq : q % 2 = b) (v : Fin r → Alg n) (hv : ∀ j, ofType 0 q (v j)) :
    parityOperator a v ∈ parityNat n r (1 - b) := by
  have hp : (fun j ↦ symbolPlus .anti a (v j)) ∈ parityNat n r (1 - b) := by
    apply Submodule.subset_span
    refine ⟨q + 1, by omega, fun j ↦ plus_type a (hv j)⟩
  have hm : (fun j ↦ symbolMinus .anti a (v j)) ∈ parityNat n r (1 - b) := by
    cases q with
    | zero =>
      have hz : (fun j ↦ symbolMinus .anti a (v j)) = 0 := by
        funext j
        exact minus_zero a (hv j)
      rw [hz]
      exact Submodule.zero_mem _
    | succ q =>
      apply Submodule.subset_span
      refine ⟨q, by omega, fun j ↦ minus_type a (hv j)⟩
  exact Submodule.sub_mem _ hp hm

/-- Wedge minus contraction exchanges the two parity spans. -/
theorem operator_mem (a : H n) {b : ℕ} (hb : b < 2)
    {v : Fin r → Alg n} (hv : v ∈ parityNat n r b) :
    parityOperator a v ∈ parityNat n r (1 - b) := by
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨q,hq,ht⟩ := hv; exact operator_generator a hb hq v ht
  | zero => simp
  | add x y hx hy ihx ihy => simpa using Submodule.add_mem _ ihx ihy
  | smul c x hx ih => simpa using Submodule.smul_mem _ c ih

/-- The operator restricted to the parity spans. -/
def parityMap (a : H n) (b : ℕ) (hb : b < 2) :
    parityNat n r b →ₗ[ℂ] parityNat n r (1 - b) where
  toFun v := ⟨parityOperator a v, operator_mem a hb v.property⟩
  map_add' x y := Subtype.ext (map_add (parityOperator (r := r) a) (x : Fin r → Alg n) (y : Fin r → Alg n))
  map_smul' c x := Subtype.ext (map_smul (parityOperator (r := r) a) c (x : Fin r → Alg n))

/-- The even and odd coefficient spans are linearly equivalent at a
nonzero covector. The inverse is the negative normalized symbol. -/
def parityEquiv (a : H n) (ha : (∑ i, ‖a i‖ ^ 2 : ℝ) ≠ 0) :
    paritySpace n r 0 ≃ₗ[ℂ] paritySpace n r 1 where
  toFun := parityMap a 0 (by decide)
  invFun y := -((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ)⁻¹ • parityMap a 1 (by decide) y
  left_inv x := by
    apply Subtype.ext
    funext j
    change -((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ)⁻¹ •
      ((symbolPlus .anti a - symbolMinus .anti a)
        ((symbolPlus .anti a - symbolMinus .anti a) (x.val j))) = x.val j
    rw [wedge_sub_contraction_square, smul_smul]
    have h : ((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha
    rw [neg_mul_neg, inv_mul_cancel₀ h, one_smul]
  right_inv y := by
    apply Subtype.ext
    funext j
    change (symbolPlus .anti a - symbolMinus .anti a)
      (-((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ)⁻¹ •
        ((symbolPlus .anti a - symbolMinus .anti a) (y.val j))) = y.val j
    exact wedge_sub_contraction_inverse a ha _
  map_add' x y := map_add (parityMap a 0 (by decide)) x y
  map_smul' c x := map_smul (parityMap a 0 (by decide)) c x

end ComplexGeometry.DolbeaultSymbol
