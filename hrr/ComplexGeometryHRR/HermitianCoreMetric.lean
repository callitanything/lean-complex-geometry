module

public import ComplexGeometry.Analysis.Dolbeault.MetricSymbol
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import ANNS.ChapterIII.HermitianMetric

@[expose] public section

/-! Change the convention for a Hermitian form exactly once. -/

noncomputable section
namespace IndexInterop

open ANNS.ChapterIII ANNS.ChapterIII.OneOne ANNS.ChapterIII.ComplexTangent
open scoped ComplexOrder

variable {n : ℕ}

/-- The index library conjugates the first argument. -/
@[instance_reducible]
def tangentMatrixCore (G : Mat n) (hG : G.PosDef) : InnerProductSpace.Core ℂ (H n) where
  inner u v := OneOne.h G v u
  conj_inner_symm u v := (h_symm hG.isHermitian u v).symm
  add_left u v w := h_add_right G u v w
  smul_left u v c := h_right G c v u
  re_inner_nonneg u := (Complex.nonneg_iff.mp (h_semidef hG.posSemidef u)).1
  definite u hu := by
    by_contra hn
    exact (ne_of_gt (h_positive hG u hn)) hu

end IndexInterop
