module

public import ComplexGeometry.Analysis.Dolbeault.ParityComparison
public import ANNS.ChapterIII.RiemannianHermitianPair
public import ANNS.ChapterIII.NormalizedDualBound
public import ComplexGeometry.Analysis.Dolbeault.ExteriorComparison
public import ComplexGeometry.Analysis.Dolbeault.LocalSymbol

/-! # The real metric and the antiholomorphic symbol -/

@[expose] public noncomputable section

open ANNS.ChapterIII ComplexTangent Matrix Complex
open ANNS.ChapterIII.OneOne ANNS.ChapterIII.Bidegree
open ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric
open ANNS.ChapterIII.Wirtinger
open scoped Classical ComplexConjugate Matrix

namespace ComplexGeometry.DolbeaultSymbol

variable {n : ℕ}

/-- In a normal frame the antiholomorphic part of the metric dual of a
vector is the vector itself. -/
theorem dualSide_metric_normal (G B : Mat n) (e : pull G B = 1)
    (v z : H n) :
    dualSide .anti B (realMatrix G (B *ᵥ v)) z = v := by
  let φ := realMatrix G (B *ᵥ v)
  have hder (w : H n) :
      fderiv ℝ (ofReal ∘ φ) z w = (g G (B *ᵥ v) w : ℂ) := by
    change fderiv ℝ (ofRealCLM ∘ φ) z w = _
    rw [fderiv_comp z ofRealCLM.differentiableAt φ.differentiableAt,
      ofRealCLM.fderiv, ContinuousLinearMap.fderiv]
    rfl
  have hh (i : Fin n) : h G (B *ᵥ v) (B *ᵥ OneOne.e i) = v i := by
    rw [← h_pull, e, h_matrix, one_mulVec, star_e, OneOne.e, dotProduct_single, mul_one]
  have h0 (i : Fin n) : g G (B *ᵥ v) (B *ᵥ OneOne.e i) = 2 * (v i).re := by
    rw [g_eq, hh]
  have h1 (i : Fin n) : g G (B *ᵥ v) (I • (B *ᵥ OneOne.e i)) = 2 * (v i).im := by
    rw [g_eq, h_right, hh]
    simp
  funext i
  change conj (D (ofReal ∘ φ) z (B *ᵥ OneOne.e i)) = v i
  rw [D, hder, hder, h0, h1]
  simp only [ofReal_mul, ofReal_ofNat]
  change (starRingEnd ℂ) ((2 * ((v i).re : ℂ) - I * (2 * ((v i).im : ℂ))) / 2) = v i
  have hinner : (2 * ((v i).re : ℂ) - I * (2 * ((v i).im : ℂ))) / 2 =
      (starRingEnd ℂ) (v i) := by
    apply Complex.ext
    · simp
    · simp
      ring
  rw [hinner, starRingEnd_self_apply]

/-- A nonzero normal-coordinate vector has nonzero real metric dual. -/
theorem metric_normal_ne_zero (G B : Mat n) (e : pull G B = 1)
    {v : H n} (hv : v ≠ 0) : realMatrix G (B *ᵥ v) ≠ 0 := by
  intro hz
  have h := dualSide_metric_normal G B e v 0
  rw [hz] at h
  apply hv
  funext i
  have hi := congrFun h i
  simpa [dualSide, dualD, D] using hi.symm

/-- The standard exterior symbol equals the metric-normalized local symbol. -/
theorem metric_clifford_symbol (G B : Mat n) (e : pull G B = 1)
    (v : Euclidean n) (z : H n) (x : ExteriorAlgebra ℂ (Euclidean n)) :
    (symbolPlus .anti (dualSide .anti B
        (realMatrix G (B *ᵥ (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n) v))) z) -
      symbolMinus .anti (dualSide .anti B
        (realMatrix G (B *ᵥ (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n) v))) z))
        (antiExterior n x) =
      antiExterior n (ExteriorAlgebra.ι ℂ v * x -
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (Euclidean n))) (innerₛₗ ℂ v) x) := by
  rw [dualSide_metric_normal G B e]
  exact (antiExterior_clifford_symbol v x).symm

end ComplexGeometry.DolbeaultSymbol
