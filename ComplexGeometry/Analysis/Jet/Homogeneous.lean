module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneous Taylor terms determined by lines through the origin
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Radial

open Filter MvPolynomial
open scoped Topology

variable {ι : Type*} [Fintype ι] {n : ℕ}
  {f g : (ι → ℂ) → ℂ} {p : FormalMultilinearSeries ℂ (ι → ℂ) ℂ}

/-- The diagonal of a multilinear form is a homogeneous polynomial. -/
theorem exists_diagonalPolynomial (A : (ι → ℂ) [×n]→L[ℂ] ℂ) :
    ∃ P : MvPolynomial ι ℂ, P.IsHomogeneous n ∧ ∀ v, eval v P = A (fun _ ↦ v) := by
  classical
  let e (i : ι) : ι → ℂ := Pi.single i (1 : ℂ)
  let P (r : Fin n → ι) : MvPolynomial ι ℂ :=
    (∏ j, X (r j)) * C (A (fun j ↦ e (r j)))
  refine ⟨∑ r, P r, IsHomogeneous.sum _ _ _ ?_, fun v ↦ ?_⟩
  · intro r _
    have h := IsHomogeneous.prod Finset.univ (fun j ↦ (X (r j) : MvPolynomial ι ℂ))
      (fun _ ↦ 1) (fun j _ ↦ isHomogeneous_X ℂ _)
    simpa [P] using h.mul (isHomogeneous_C ι (A (fun j ↦ e (r j))))
  · have hv : ∑ i, v i • e i = v := by
      ext j
      simp [Finset.sum_apply, e, Pi.single_apply]
    have h := A.map_sum (α := fun _ ↦ ι) (fun _ i ↦ v i • e i)
    rw [show (fun _ : Fin n ↦ ∑ i, v i • e i) = (fun _ ↦ v) by rw [hv]] at h
    rw [h, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simpa [P, map_prod] using (A.map_smul_univ (fun j ↦ v (r j)) (fun j ↦ e (r j))).symm

private theorem direction (hp : HasFPowerSeriesAt f p 0) (n : ℕ) (v : ι → ℂ) :
    (swap dslope (0 : ℂ))^[n] (fun t : ℂ ↦ f (t • v)) 0 = p n (fun _ ↦ v) := by
  let L := ContinuousLinearMap.toSpanSingleton ℂ v
  have hq : HasFPowerSeriesAt (fun t : ℂ ↦ f (t • v)) (p.compContinuousLinearMap L) 0 :=
    HasFPowerSeriesAt.compContinuousLinearMap (u := L) (by simpa using hp)
  rw [← (hq.has_fpower_series_iterate_dslope_fslope n).coeff_zero 1,
    ← FormalMultilinearSeries.coeff, FormalMultilinearSeries.coeff_iterate_fslope, zero_add]
  change p n (fun _ ↦ (1 : ℂ) • v) = _
  simp

/-- The homogeneous polynomial of degree `n` in the Taylor expansion at zero.
For a function without such an expansion we assign zero. -/
def jet (f : (ι → ℂ) → ℂ) (n : ℕ) : MvPolynomial ι ℂ := by
  classical
  exact if hf : AnalyticAt ℂ f 0 then (exists_diagonalPolynomial (hf.choose n)).choose else 0

theorem homogeneous_jet (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    (jet f n).IsHomogeneous n := by
  rw [jet, dite_eq_left hf]
  exact (exists_diagonalPolynomial (hf.choose n)).choose_spec.1

theorem eval_jet (hf : AnalyticAt ℂ f 0) (n : ℕ) (v : ι → ℂ) :
    eval v (jet f n) = (swap dslope (0 : ℂ))^[n] (fun t : ℂ ↦ f (t • v)) 0 := by
  rw [jet, dite_eq_left hf, direction hf.choose_spec]
  exact (exists_diagonalPolynomial (hf.choose n)).choose_spec.2 v

theorem eval_jet_of_series (hp : HasFPowerSeriesAt f p 0) (n : ℕ) (v : ι → ℂ) :
    eval v (jet f n) = p n (fun _ ↦ v) := by
  rw [eval_jet hp.analyticAt, direction hp]

theorem jet_congr (hf : AnalyticAt ℂ f 0) (h : f =ᶠ[𝓝 0] g) (n : ℕ) :
    jet f n = jet g n := by
  obtain ⟨p, hp⟩ := hf
  refine (homogeneous_jet hp.analyticAt n).funext
    (homogeneous_jet (hp.congr h).analyticAt n) (fun v ↦ ?_)
  rw [eval_jet_of_series hp, eval_jet_of_series (hp.congr h)]

theorem jet_add (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    jet (f + g) n = jet f n + jet g n := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine (homogeneous_jet (hp.add hq).analyticAt n).funext
    ((homogeneousSubmodule ι ℂ n).add_mem
      (homogeneous_jet hp.analyticAt n) (homogeneous_jet hq.analyticAt n)) (fun v ↦ ?_)
  rw [eval_jet_of_series (hp.add hq), map_add,
    eval_jet_of_series hp, eval_jet_of_series hq]
  rfl

theorem jet_smul (hf : AnalyticAt ℂ f 0) (c : ℂ) (n : ℕ) :
    jet (c • f) n = c • jet f n := by
  obtain ⟨p, hp⟩ := hf
  have h : HasFPowerSeriesAt (c • f) (c • p) 0 := hp.const_smul
  refine (homogeneous_jet h.analyticAt n).funext
    ((homogeneousSubmodule ι ℂ n).smul_mem c (homogeneous_jet hp.analyticAt n)) (fun v ↦ ?_)
  rw [eval_jet_of_series h, ← C_mul', map_mul, eval_C, eval_jet_of_series hp]
  rfl

end ComplexGeometry.Radial
