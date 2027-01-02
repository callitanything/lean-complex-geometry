module

public import ComplexGeometry.Analysis.Jet.Selection
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Bounding the dimension of a linear system by its attained exponents
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Radial

open Module

variable {ι I V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
  (m : MonomialOrder ι) (L : I → V →ₗ[ℂ] ((ι → ℂ) → ℂ))
  (ha : ∀ i s, AnalyticAt ℂ (L i s) 0) {N : ℕ}

/-- At each center, it is enough to retain one coefficient for each
initial exponent attained there. -/
theorem coefficients_injective
    (h : ∀ s, (∀ i, ∀ n ≤ N, jet (L i s) n = 0) → s = 0) :
    Injective (LinearMap.pi (fun i ↦ coefficients m N (L i) (ha i))) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro s hs
  exact h s fun i _ hn ↦ jet_eq_zero_of_coefficients_eq_zero
    m N (L i) (ha i) (congrFun hs i) hn

variable [Fintype I]

include ha in
theorem finrank_le_of_jet_detection
    (h : ∀ s, (∀ i, ∀ n ≤ N, jet (L i s) n = 0) → s = 0)
    {B : ℕ} (hb : ∀ i, Nat.card (indices m (L i) N) ≤ B) :
    finrank ℂ V ≤ Fintype.card I * B := by
  classical
  let : ∀ i, Fintype (indices m (L i) N) :=
    fun i ↦ (indices_bound m (L i) N).1.fintype
  have hd := LinearMap.finrank_le_finrank_of_injective
    (coefficients_injective m L ha h)
  rw [finrank_pi_fintype] at hd
  refine hd.trans ?_
  rw [← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  rw [finrank_pi, ← Nat.card_eq_fintype_card]
  exact hb i

end ComplexGeometry.Radial
