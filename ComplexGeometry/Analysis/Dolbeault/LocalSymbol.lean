module

public import ComplexGeometry.Analysis.Dolbeault.SymbolParity
public import ANNS.ChapterIII.DolbeaultChartScalar

/-! # The local first-order symbol in a normal coframe -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
open ANNS.ChapterIII.Bidegree.FiberHodge ANNS.ChapterIII.OneOne
open ANNS.ChapterIII.Bidegree.WithFrame.Connection
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart
open scoped Classical ComplexConjugate Topology ContDiff TensorProduct

namespace ComplexGeometry.DolbeaultSymbol

variable {m r : ℕ} {Ω : Opens (H m)} {z : H m}
variable {φ : H m → ℝ} {ξ : Fin (m * 2) → ℂ}

/-- In a normal coframe the combined local symbol is wedge minus contraction. -/
theorem normal_local_symbol (G : BaseMetric Ω) (Γ : Square Ω r) (B : Mat m)
    (e : pull (G.m z) B = 1) (hz : z ∈ Ω) (hd : DifferentiableAt ℝ φ z)
    (he : ∀ i, ξ i = fderiv ℝ (Complex.ofReal ∘ φ) z (axisR i))
    (u : Column Ω r) (l : Fin r) :
    back B (value z ((antiFirst Ω r).total ξ u + (daggerFirst G Γ).total ξ u) l) =
      (symbolPlus .anti (dualSide .anti B φ z) -
        symbolMinus .anti (dualSide .anti B φ z)) (back B (value z u l)) := by
  rw [map_add, Pi.add_apply, value_anti hz hd he, value_dagger G Γ hz hd he,
    map_add, back_symbol, normal_adjoint_symbol e]
  simp only [sub_eq_add_neg, LinearMap.add_apply, LinearMap.neg_apply]

/-- A nonzero real differential induces an equivalence between the two
normal-coordinate parity spaces. -/
def normalParityEquiv (G : BaseMetric Ω) (B : Mat m)
    (e : pull (G.m z) B = 1) (hd : DifferentiableAt ℝ φ z)
    (hne : fderiv ℝ φ z ≠ 0) :
    paritySpace m r 0 ≃ₗ[ℂ] paritySpace m r 1 :=
  parityEquiv (dualSide .anti B φ z)
    (ne_of_gt (real_symbol_positive (isUnit_of_pull_one e) hd hne))

/-- The equivalence acts by the actual local principal symbol after the
normal-coframe change. -/
theorem normalParityEquiv_apply (G : BaseMetric Ω) (Γ : Square Ω r) (B : Mat m)
    (e : pull (G.m z) B = 1) (hz : z ∈ Ω) (hd : DifferentiableAt ℝ φ z)
    (hne : fderiv ℝ φ z ≠ 0)
    (he : ∀ i, ξ i = fderiv ℝ (Complex.ofReal ∘ φ) z (axisR i))
    (u : Column Ω r)
    (hu : (fun l ↦ back B (value z u l)) ∈ paritySpace m r 0) :
    (normalParityEquiv G B e hd hne ⟨_, hu⟩).val =
      fun l ↦ back B (value z ((antiFirst Ω r).total ξ u +
        (daggerFirst G Γ).total ξ u) l) := by
  funext l
  exact (normal_local_symbol G Γ B e hz hd he u l).symm

end ComplexGeometry.DolbeaultSymbol
