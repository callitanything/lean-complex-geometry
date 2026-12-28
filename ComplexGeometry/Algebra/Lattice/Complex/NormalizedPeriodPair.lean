module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-!
# The lattice of a normalized pair of periods
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable (τ : ℂ)

/-- The periods of the second integral class minus the period ratio times the first. -/
def periodEmbedding : ℤ × ℤ →+ ℂ :=
  (Int.castRingHom ℂ).toAddMonoidHom.comp (AddMonoidHom.snd ℤ ℤ) -
    τ • (Int.castRingHom ℂ).toAddMonoidHom.comp (AddMonoidHom.fst ℤ ℤ)

theorem periodEmbedding_apply (a : ℤ × ℤ) :
    periodEmbedding τ a = (a.2 : ℂ) - τ * (a.1 : ℂ) := by
  rfl

variable {τ}

theorem injective_periodEmbedding (hτ : 0 < τ.im) : Injective (periodEmbedding τ) := by
  intro a b hab
  rw [periodEmbedding_apply, periodEmbedding_apply] at hab
  have him := congrArg Complex.im hab
  simp only [Complex.sub_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
    mul_zero, zero_sub] at him
  have h₁ : (a.1 : ℝ) = (b.1 : ℝ) := by nlinarith
  have h₁' : a.1 = b.1 := by exact_mod_cast h₁
  have hre := congrArg Complex.re hab
  simp only [Complex.sub_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im,
    Complex.intCast_re, mul_zero, sub_zero] at hre
  have h₂ : (a.2 : ℝ) = (b.2 : ℝ) := by rw [h₁] at hre; linarith
  have h₂' : a.2 = b.2 := by exact_mod_cast h₂
  exact Prod.ext h₁' h₂'

theorem linearIndependent_one_period (hτ : 0 < τ.im) :
    LinearIndependent ℝ ![(1 : ℂ), τ] := by
  rw [linearIndependent_fin2]
  constructor
  · intro h
    have := congrArg Complex.im h
    simp at this
    linarith
  · intro a h
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.smul_im,
      Complex.smul_re, Complex.one_im, Complex.one_re] at him hre
    simp only [smul_eq_mul] at him hre
    have ha : a = 0 := by nlinarith
    simp [ha] at hre

/-- The period pair spanning the image of the two integral coefficients. -/
def normalizedPeriodPair (hτ : 0 < τ.im) : PeriodPair where
  ω₁ := 1
  ω₂ := τ
  indep := linearIndependent_one_period hτ

theorem mem_normalizedPeriodPair_lattice (hτ : 0 < τ.im) {z : ℂ} :
    z ∈ (normalizedPeriodPair hτ).lattice ↔ ∃ a, periodEmbedding τ a = z := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, h⟩
    refine ⟨(-n, m), ?_⟩
    rw [periodEmbedding_apply]
    simpa [normalizedPeriodPair, mul_comm, sub_eq_add_neg] using h
  · rintro ⟨⟨m, n⟩, h⟩
    refine ⟨n, -m, ?_⟩
    rw [periodEmbedding_apply] at h
    simpa [normalizedPeriodPair, mul_comm, sub_eq_add_neg] using h

end ComplexGeometry
