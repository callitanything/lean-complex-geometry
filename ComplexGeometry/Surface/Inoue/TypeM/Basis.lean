module

public import ComplexGeometry.Surface.Inoue.TypeM.Data
public import ComplexGeometry.Surface.Inoue.Group.IntegralPeriods
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Passing from integral eigenvector coordinates to the translation lattice
-/

@[expose] public noncomputable section

open Function Set Module

namespace ComplexGeometry.InoueMData

/-- The action of the two multipliers on the three-dimensional real level. -/
def linear (a : ℝ) (b : ℂ) : ℝ × ℂ →+ ℝ × ℂ where
  toFun x := (a * x.1, b * x.2)
  map_zero' := by simp
  map_add' x y := by ext <;> simp [mul_add]

theorem linear_injective {a : ℝ} {b : ℂ} (ha : 1 < a) (hb : b.im ≠ 0) :
    Injective (linear a b) := by
  intro x y he
  have ha' := (one_pos.trans ha).ne'
  have hb' : b ≠ 0 := fun h ↦ hb (by rw [h]; rfl)
  exact Prod.ext (mul_left_cancel₀ ha' (congrArg Prod.fst he))
    (mul_left_cancel₀ hb' (congrArg Prod.snd he))

def ofPeriods (M : Matrix (Fin 3) (Fin 3) ℤ) (hm : M.det = 1)
    (a : ℝ) (b : ℂ) (ha : 1 < a) (hb : b.im ≠ 0) (hv : a * ‖b‖ ^ 2 = 1)
    (v : Fin 3 → ℝ × ℂ) (hi : LinearIndependent ℝ v)
    (he : ∀ i, linear a b (v i) = ∑ j, M i j • v j) : InoueMData := by
  let B : Basis (Fin 3) ℝ (ℝ × ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank' v hi
      (by simp [finrank_prod, Complex.finrank_real_complex])
  have heq : ⇑B = v := by funext i; simp [B]
  letI : DiscreteTopology (Submodule.span ℤ (range v)) := by rw [← heq]; infer_instance
  letI : IsZLattice ℝ (Submodule.span ℤ (range v)) := by
    constructor
    rw [← heq]
    exact IsZLattice.span_top (K := ℝ) (L := Submodule.span ℤ (range B))
  exact ⟨Submodule.span ℤ (range v), a, b, ha, hb, hv,
    integral_matrix_stable M (by rw [hm]; exact isUnit_one) v _ (linear_injective ha hb) he⟩

theorem ofPeriods_lattice (M : Matrix (Fin 3) (Fin 3) ℤ) (hm : M.det = 1)
    (a : ℝ) (b : ℂ) (ha : 1 < a) (hb : b.im ≠ 0) (hv : a * ‖b‖ ^ 2 = 1)
    (v : Fin 3 → ℝ × ℂ) (hi : LinearIndependent ℝ v)
    (he : ∀ i, linear a b (v i) = ∑ j, M i j • v j) :
    (ofPeriods M hm a b ha hb hv v hi he).L = Submodule.span ℤ (range v) := rfl

end ComplexGeometry.InoueMData
