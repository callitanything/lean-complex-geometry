module

public import ANNS.ChapterIII.DolbeaultProbeBox
public import ANNS.ChapterIII.SmoothFunctionAction
public import ANNS.ChapterIII.DolbeaultHodgeSummands

/-!
# Local first-order rules for the Dolbeault operator and its adjoint

The columns here are the actual display components of forms. The scalar is
local to the display; no global extension of it is needed.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe
open HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart
open ANNS.ChapterIII.Bidegree
open ANNS.ChapterIII.Bidegree.WithFrame
open ANNS.ChapterIII.Bidegree.WithFrame.Connection
open scoped ContDiff Manifold Classical

namespace ComplexGeometry.DolFirstOrder

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} {U : Opens X} {p q : ℕ}

/-- The column of a form in a display contained in its domain. -/
def column (a : P.Inside U) (v : P.Form U p q) : Column a.val.domain r :=
  (P.asMixed U p q v).val a

/-- The actual Dolbeault differential is `antiFirst` on each display. -/
theorem dbar_column (a : P.Inside U) (v : P.Form U p q) :
    column a (P.dbar U p q v) = (antiFirst a.val.domain r).act (column a v) := by
  change (P.asMixed U p (q+1) (P.dbar U p q v)).val a = _
  rw [← Hodge.anti_typed v]
  rfl

/-- Multiplication of a form reads as scalar multiplication of its display column. -/
theorem column_mul {f : X → ℂ} (hf : P.SmoothOn U f)
    (a : P.Inside U) (v : P.Form U p q) :
    column a (hf.mul v) = scale (hf.read a) (column a v) := rfl

/-- The actual Dolbeault differential obeys the local first-order rule. -/
theorem dbar_mul_column {f : X → ℂ} (hf : P.SmoothOn U f)
    (a : P.Inside U) (v : P.Form U p q) :
    column a (P.dbar U p q (hf.mul v)) =
      scale (hf.read a) (column a (P.dbar U p q v)) +
        ∑ i, scale (derivR i (hf.read a)) ((antiFirst a.val.domain r).coeff i (column a v)) := by
  rw [dbar_column, column_mul, (antiFirst a.val.domain r).product, dbar_column]

/-- Pointwise, the coefficients multiply genuine real directional derivatives. -/
theorem dbar_mul_value {f : X → ℂ} (hf : P.SmoothOn U f)
    (a : P.Inside U) (v : P.Form U p q) {z : H a.val.dim} (hz : z ∈ a.val.domain) :
    value z (column a (P.dbar U p q (hf.mul v))) =
      (hf.read a).val z • value z (column a (P.dbar U p q v)) +
        ∑ i, (fderiv ℝ (hf.read a).val z (axisR i)) •
          value z ((antiFirst a.val.domain r).coeff i (column a v)) := by
  rw [dbar_mul_column, map_add, map_sum, value_scale]
  simp only [value_scale, derivR_eq hz]

variable {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
variable [T2Space X] [CompactSpace X]

/-- The actual formal adjoint is `daggerFirst` on each global display. -/
theorem dagger_column (a : P.Inside ⊤) (v : P.Form ⊤ p (q+1)) :
    column a (Hodge.dagger g h p q v) =
      (daggerFirst (a.val.baseMetric g) (h.Γ a.val)).act (column a v) := by
  change (P.asMixed ⊤ p q (Hodge.dagger g h p q v)).val a = _
  rw [Hodge.dagger_mixed]
  rfl

omit [T2Space X] [CompactSpace X] in
/-- The local scalar product rule for the actual Dolbeault column. -/
theorem dbar_column_product (a : P.Inside U) (v : P.Form U p q)
    (f : Scalar a.val.domain) :
    (antiFirst a.val.domain r).act (scale f (column a v)) =
      scale f (column a (P.dbar U p q v)) +
        ∑ i, scale (derivR i f) ((antiFirst a.val.domain r).coeff i (column a v)) := by
  rw [(antiFirst a.val.domain r).product, dbar_column]

/-- The local scalar product rule for the actual formal-adjoint column. -/
theorem dagger_column_product (a : P.Inside ⊤) (v : P.Form ⊤ p (q+1))
    (f : Scalar a.val.domain) :
    (daggerFirst (a.val.baseMetric g) (h.Γ a.val)).act (scale f (column a v)) =
      scale f (column a (Hodge.dagger g h p q v)) +
        ∑ i, scale (derivR i f)
          ((daggerFirst (a.val.baseMetric g) (h.Γ a.val)).coeff i (column a v)) := by
  rw [(daggerFirst (a.val.baseMetric g) (h.Γ a.val)).product, dagger_column]

/-- The actual formal adjoint obeys the local first-order rule. -/
theorem dagger_mul_column {f : X → ℂ} (hf : P.SmoothOn ⊤ f)
    (a : P.Inside ⊤) (v : P.Form ⊤ p (q+1)) :
    column a (Hodge.dagger g h p q (hf.mul v)) =
      scale (hf.read a) (column a (Hodge.dagger g h p q v)) +
        ∑ i, scale (derivR i (hf.read a))
          ((daggerFirst (a.val.baseMetric g) (h.Γ a.val)).coeff i (column a v)) := by
  rw [dagger_column, column_mul, (daggerFirst (a.val.baseMetric g) (h.Γ a.val)).product,
    dagger_column]

/-- The adjoint rule has the same real directional derivatives. -/
theorem dagger_mul_value {f : X → ℂ} (hf : P.SmoothOn ⊤ f)
    (a : P.Inside ⊤) (v : P.Form ⊤ p (q+1))
    {z : H a.val.dim} (hz : z ∈ a.val.domain) :
    value z (column a (Hodge.dagger g h p q (hf.mul v))) =
      (hf.read a).val z • value z (column a (Hodge.dagger g h p q v)) +
        ∑ i, (fderiv ℝ (hf.read a).val z (axisR i)) •
          value z ((daggerFirst (a.val.baseMetric g) (h.Γ a.val)).coeff i (column a v)) := by
  rw [dagger_mul_column, map_add, map_sum, value_scale]
  simp only [value_scale, derivR_eq hz]

end ComplexGeometry.DolFirstOrder
