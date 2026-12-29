module

public import ComplexGeometry.Analysis.Jet.Initial
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Selecting just the Taylor coefficients attained by initial exponents
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Radial

open Filter MvPolynomial
open scoped Topology

variable {ι V : Type*}

/-- Exponents up to the cutoff attained as initial exponents in a linear system. -/
def indices (m : MonomialOrder ι) (F : V → (ι → ℂ) → ℂ) (N : ℕ) : Set (ι →₀ ℕ) :=
  {a | a.degree ≤ N ∧ ∃ s, HasInitial m (F s) a}

variable (m : MonomialOrder ι) (F : V → (ι → ℂ) → ℂ) (N : ℕ)

theorem coordinate_bound (a : indices m F N) (i : ι) : a.val i ≤ N :=
  (Finsupp.le_degree i a.val).trans a.property.1

/-- Bounding each exponent separately already gives an estimate in the ambient dimension. -/
theorem indices_bound [Fintype ι] :
    (indices m F N).Finite ∧ Nat.card (indices m F N) ≤ (N + 1) ^ Fintype.card ι := by
  classical
  let insertBox (a : indices m F N) (i : ι) : Fin (N + 1) :=
    ⟨a.val i, Nat.lt_succ_of_le (coordinate_bound m F N a i)⟩
  have hi : Injective insertBox := by
    intro a b h
    exact Subtype.ext (Finsupp.ext fun i ↦ congrArg Fin.val (congrFun h i))
  exact ⟨Finite.of_injective _ hi, by
    simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using Nat.card_le_card_of_injective _ hi⟩

variable [Fintype ι] [AddCommGroup V] [Module ℂ V]
  (L : V →ₗ[ℂ] ((ι → ℂ) → ℂ)) (ha : ∀ s, AnalyticAt ℂ (L s) 0)

/-- Take one Taylor coefficient for each attained exponent. -/
def coefficients (m : MonomialOrder ι) (N : ℕ) (L : V →ₗ[ℂ] ((ι → ℂ) → ℂ))
    (ha : ∀ s, AnalyticAt ℂ (L s) 0) : V →ₗ[ℂ] (indices m L N → ℂ) where
  toFun s a := (jet (L s) a.val.degree).coeff a.val
  map_add' s t := by
    funext a
    rw [map_add, jet_add (ha s) (ha t)]
    simp
  map_smul' c s := by
    funext a
    rw [map_smul, jet_smul (ha s)]
    simp

theorem jet_eq_zero_of_coefficients_eq_zero {s : V} (h : coefficients m N L ha s = 0)
    {k : ℕ} (hk : k ≤ N) : jet (L s) k = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_contra hn
    have hz := fun j (hj : j < k) ↦ ih j hj (le_trans hj.le hk)
    let a := m.degree (jet (L s) k)
    have hd : a.degree = k := by
      by_contra he
      exact (m.coeff_degree_ne_zero_iff.mpr hn) ((homogeneous_jet (ha s) k).coeff_eq_zero he)
    have ha' : a ∈ indices m L N :=
      ⟨hd.trans_le hk, s, hasInitial_of_jet m (ha s) hz hn⟩
    have hh : (jet (L s) a.degree).coeff a = 0 := congrFun h ⟨a, ha'⟩
    rw [hd] at hh
    exact (m.coeff_degree_ne_zero_iff.mpr hn) hh

end ComplexGeometry.Radial
