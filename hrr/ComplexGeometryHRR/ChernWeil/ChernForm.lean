module

public import ComplexGeometryHRR.ChernWeil.LocalTrace
public import ComplexGeometryHRR.ChernWeil.ChernNewton
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import AtiyahSinger.Topology.EvenCohomologyRing

/-!
# Chern forms from power sums

Closed forms `P₁, P₂, …` with `Pₖ` of degree `2k` determine closed forms `c₀ = 1, c₁, c₂, …` by
Newton's identities `k cₖ = ∑ (-1)^(k-1-j) cⱼ ∧ Pₖ₋ⱼ`, where `j` runs from `0` to `k - 1`.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open TauCeti ComplexGeometry ComplexGeometry.Singular AtiyahSinger CategoryTheory Finset
open scoped Manifold ContDiff

variable {F M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
  [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

/-- The same closed form in an equal degree. -/
def castClosed {m n : ℕ} (h : m = n) : complexClosedForms F M m ≃ₗ[ℂ] complexClosedForms F M n :=
  LinearEquiv.cast (R := ℂ) (M := fun q : ℕ ↦ complexClosedForms F M q) h

variable (F M) in
/-- The constant function one as a closed form. The same form without the proof is `unitForm`. -/
def closedOne : complexClosedForms F M 0 :=
  ⟨SmoothForm.ofFunction (ContMDiffMap.const 1), by
    change mextDerivₗ 𝓘(ℝ, F) 0 _ = 0
    refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
    have hv : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    rw [hv, mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero]
    exact DFunLike.congr_fun (mfderiv_const (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, ℂ)) (c := (1 : ℂ))
      (x := x)) (v 0)⟩

theorem castClosed_val {m n : ℕ} (h : m = n) (φ : complexClosedForms F M m) :
    (castClosed h φ).val = castForm h φ.val := by
  subst h
  rfl

theorem closedOne_wedge {k : ℕ} (φ : complexClosedForms F M k) :
    castClosed (Nat.zero_add k) (complexClosedWedge (closedOne F M) φ) = φ := by
  apply Subtype.ext
  rw [castClosed_val]
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  rw [SmoothForm.cast_apply]
  refine (mulForm_zero_left_apply (closedOne F M).val φ.val x _).trans ?_
  have h1 : (closedOne F M).val.val x 0 = 1 := congrFun (SmoothForm.ofFunction_apply_zero _) x
  rw [h1, one_mul]
  rfl

/-- The forms determined by given power sums through Newton's identities. -/
def newtonForm (P : ∀ k, complexClosedForms F M (2 * k)) : ∀ k, complexClosedForms F M (2 * k)
  | 0 => closedOne F M
  | k + 1 => ((k + 1 : ℕ) : ℂ)⁻¹ • ∑ j : Fin (k + 1), (-1 : ℤ) ^ (k - j.1) •
      castClosed (by have := j.2; omega) (complexClosedWedge (newtonForm P j.1) (P (k + 1 - j.1)))
decreasing_by exact j.2

theorem newtonForm_zero (P : ∀ k, complexClosedForms F M (2 * k)) :
    newtonForm P 0 = closedOne F M := by
  rw [newtonForm]

/-- **Newton's identities** for the forms. -/
theorem newtonForm_succ (P : ∀ k, complexClosedForms F M (2 * k)) (k : ℕ) :
    (k + 1) • newtonForm P (k + 1) = ∑ j : Fin (k + 1), (-1 : ℤ) ^ (k - j.1) •
      castClosed (by have := j.2; omega)
        (complexClosedWedge (newtonForm P j.1) (P (k + 1 - j.1))) := by
  rw [newtonForm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (by
    exact_mod_cast Nat.succ_ne_zero k), one_smul]

/-- The first form is the first power sum. -/
theorem newtonForm_one (P : ∀ k, complexClosedForms F M (2 * k)) : newtonForm P 1 = P 1 := by
  have h : (1 : ℕ) • newtonForm P 1 = _ := newtonForm_succ P 0
  rw [one_smul, Fin.sum_univ_one] at h
  refine h.trans ((one_smul ℤ _).trans ?_)
  have hw : complexClosedWedge (newtonForm P 0) (P 1) = complexClosedWedge (closedOne F M) (P 1) :=
    congrArg (complexClosedWedge · (P 1)) (newtonForm_zero P)
  exact (congrArg (castClosed (Nat.zero_add (2 * 1))) hw).trans (closedOne_wedge (P 1))

section Classes

variable [FiniteDimensional ℝ F] [T2Space M] [SigmaCompactSpace M]

/-- The class of a closed form of degree `2k` in the ring of even cohomology. -/
def evenDeRhamClass (k : ℕ) : complexClosedForms F M (2 * k) →+ SingularEvenCohomology ℂ M where
  toFun φ := singularEvenCohomologyOf ℂ M k (deRhamSingular F M (2 * k) (Submodule.Quotient.mk φ))
  map_zero' := by rw [Submodule.Quotient.mk_zero, map_zero, map_zero]
  map_add' φ ψ := by rw [Submodule.Quotient.mk_add, map_add, map_add]

theorem evenDeRhamClass_wedge {p q k : ℕ} (h : p + q = k) (h' : 2 * p + 2 * q = 2 * k)
    (φ : complexClosedForms F M (2 * p)) (ψ : complexClosedForms F M (2 * q)) :
    evenDeRhamClass k (castClosed h' (complexClosedWedge φ ψ)) =
      evenDeRhamClass p φ * evenDeRhamClass q ψ := by
  subst h
  have hc {m n : ℕ} (e : m = n) (φ : complexClosedForms F M m) :
      deRhamSingular F M n (Submodule.Quotient.mk (castClosed e φ)) =
        (eqToIso (congrArg (singularCohomology ℂ M) e)).hom
          (deRhamSingular F M m (Submodule.Quotient.mk φ)) := by
    subst e
    rfl
  refine Eq.trans ?_ (singularEvenCohomologyOf_cup ℂ M p q _ _)
  refine congrArg (singularEvenCohomologyOf ℂ M (p + q)) ((hc h' _).trans ?_)
  refine congrArg (eqToIso (congrArg (singularCohomology ℂ M) h')).hom ?_
  rw [← complexDeRhamProduct_mk]
  exact deRhamSingular_product _ _

/-- Classes that satisfy Newton's identities with the classes of the given forms are the classes of
the forms determined by Newton's identities. -/
theorem evenDeRhamClass_newtonForm (P : ∀ k, complexClosedForms F M (2 * k))
    (c : ℕ → SingularEvenCohomology ℂ M) (h0 : c 0 = 1)
    (hc : ∀ k : ℕ, (k : SingularEvenCohomology ℂ M) * c k = (-1) ^ (k + 1) *
      ∑ a ∈ antidiagonal k with a.1 < k,
        (-1) ^ a.1 * c a.1 * evenDeRhamClass a.2 (P a.2))
    {k : ℕ} (hk : k ≠ 0) : evenDeRhamClass k (newtonForm P k) = c k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hterm (j : Fin (k + 1)) (h' : 2 * j.1 + 2 * (k + 1 - j.1) = 2 * (k + 1)) :
        evenDeRhamClass (k + 1) (castClosed h'
          (complexClosedWedge (newtonForm P j.1) (P (k + 1 - j.1)))) =
            c j.1 * evenDeRhamClass (k + 1 - j.1) (P (k + 1 - j.1)) := by
      by_cases hj : j.1 = 0
      · obtain rfl : j = 0 := Fin.ext hj
        have hw : complexClosedWedge (newtonForm P 0) (P (k + 1)) =
            complexClosedWedge (closedOne F M) (P (k + 1)) :=
          congrArg (complexClosedWedge · (P (k + 1))) (newtonForm_zero P)
        have h := congrArg (evenDeRhamClass (k + 1)) ((congrArg (castClosed
          (Nat.zero_add (2 * (k + 1)))) hw).trans (closedOne_wedge (P (k + 1))))
        refine h.trans ?_
        change _ = c 0 * evenDeRhamClass (k + 1) (P (k + 1))
        rw [h0, one_mul]
      · rw [evenDeRhamClass_wedge (by have := j.2; omega), ih j.1 (by omega) hj]
    have h₁ := congrArg (evenDeRhamClass (k + 1)) (newtonForm_succ P k)
    rw [map_nsmul, map_sum] at h₁
    have h₂ : ((k + 1 : ℕ) : SingularEvenCohomology ℂ M) * c (k + 1) =
        ∑ j : Fin (k + 1), (-1 : ℤ) ^ (k - j.1) •
          (c j.1 * evenDeRhamClass (k + 1 - j.1) (P (k + 1 - j.1))) := by
      rw [hc, Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, ite_eq_right (lt_irrefl _), add_zero, Finset.mul_sum,
        ← Fin.sum_univ_eq_sum_range (fun j ↦ (-1 : SingularEvenCohomology ℂ M) ^ (k + 1 + 1) *
          if j < k + 1 then (-1) ^ j * c j * evenDeRhamClass (k + 1 - j) (P (k + 1 - j)) else 0)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hs : (-1 : SingularEvenCohomology ℂ M) ^ (k + 1 + 1) * (-1) ^ j.1 =
          (-1) ^ (k - j.1) := by
        rw [← pow_add, show k + 1 + 1 + j.1 = (k - j.1) + 2 * (j.1 + 1) by have := j.2; omega,
          pow_add, pow_mul]
        simp
      rw [ite_eq_left j.2, ← mul_assoc, ← mul_assoc, hs, zsmul_eq_mul, mul_assoc]
      push_cast
      rfl
    have h₃ : (k + 1) • evenDeRhamClass (k + 1) (newtonForm P (k + 1)) = (k + 1) • c (k + 1) := by
      rw [h₁, nsmul_eq_mul, h₂]
      exact Finset.sum_congr rfl fun j _ ↦ (map_zsmul _ _ _).trans (congrArg _ (hterm j _))
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at h₃
    exact smul_right_injective _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) h₃

end Classes

end IndexInterop.ChernWeil
