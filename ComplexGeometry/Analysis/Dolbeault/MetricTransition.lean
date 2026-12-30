module

public import ComplexGeometry.Analysis.Dolbeault.ColumnTransition
public import ANNS.ChapterIII.MetricStarChange
public import ANNS.ChapterIII.FrameBaseMetric
public import ANNS.ChapterIII.DolbeaultChartPrincipal

/-! # Metric transport of the simultaneous Dolbeault symbol -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Matrix Complex ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe
open HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.Bidegree.WithFrame ANNS.ChapterIII.Bidegree.WithFrame.Connection
open ANNS.ChapterIII.OneOne
open ComplexGeometry.DolCoordinates ComplexGeometry.DolParityCoordinates
open scoped Classical ComplexConjugate Matrix ComplexOrder

namespace ComplexGeometry.DolParityTransition

variable {n m r s : ℕ}

/-- Exterior multiplication is left multiplication by its generating letter. -/
theorem symbolPlus_eq_gen (t : Side) (α : H n) (v : Alg n) :
    symbolPlus t α v = gen t α * v := by
  rw [symbolPlus_apply, gen_sum, Finset.sum_mul]
  simp only [smul_mul_assoc]

/-- Pullback commutes with holomorphic exterior multiplication. -/
theorem back_symbolPlus_hol (J : Matrix (Fin n) (Fin m) ℂ)
    (α : H n) (v : Alg n) :
    back J (symbolPlus .hol α v) = symbolPlus .hol (α ᵥ* J) (back J v) := by
  rw [symbolPlus_eq_gen, map_mul, back_hol, symbolPlus_eq_gen]

/-- Pullback commutes with antiholomorphic exterior multiplication. -/
theorem back_symbolPlus_anti (J : Matrix (Fin n) (Fin m) ℂ)
    (α : H n) (v : Alg n) :
    back J (symbolPlus .anti α v) =
      symbolPlus .anti (conj ((conj α) ᵥ* J)) (back J v) := by
  rw [symbolPlus_eq_gen, map_mul, symbolPlus_eq_gen]
  have hb := back_anti J (conj α)
  simp only [starRingEnd_self_apply] at hb
  rw [hb]

/-- The metric-dependent adjoint term in the actual first-order symbol. -/
def metricAdjointSymbol (G : Mat n) (α : H n) : Module.End ℂ (Alg n) :=
  (metricHodge G).comp ((symbolPlus .hol α).comp (metricHodge G))

/-- The adjoint term is natural under arbitrary invertible changes when the
metric is pulled back along the same change. -/
theorem back_metricAdjointSymbol (G J : Mat n) (hG : G.PosDef) (hJ : J.det ≠ 0)
    (α : H n) (v : Alg n) :
    back J (metricAdjointSymbol G α v) =
      metricAdjointSymbol (pull G J) (α ᵥ* J) (back J v) := by
  simp only [metricAdjointSymbol, LinearMap.comp_apply]
  rw [← metricHodge_pull hG hJ, back_symbolPlus_hol,
    ← metricHodge_pull hG hJ]

/-- Wedge plus the metric-dependent adjoint term, before normalization. -/
def metricSymbol (G : Mat n) (α β : H n) : Module.End ℂ (Alg n) :=
  symbolPlus .anti β + metricAdjointSymbol G α

/-- The full first-order symbol transports with the metric and the two
conjugate blocks. No unitarity assumption is made on the tangent change. -/
theorem back_metricSymbol (G J : Mat n) (hG : G.PosDef) (hJ : J.det ≠ 0)
    (α β : H n) (v : Alg n) :
    back J (metricSymbol G α β v) =
      metricSymbol (pull G J) (α ᵥ* J) (conj ((conj β) ᵥ* J)) (back J v) := by
  simp only [metricSymbol, LinearMap.add_apply, map_add,
    back_symbolPlus_anti, back_metricAdjointSymbol G J hG hJ]

/-- Simultaneous coefficient and exterior changes intertwine the symbol. -/
theorem columnPull_metricSymbol (C : Matrix (Fin s) (Fin r) ℂ)
    (G J : Mat n) (hG : G.PosDef) (hJ : J.det ≠ 0)
    (α β : H n) (v : Fin r → Alg n) :
    columnPull C J (fun j ↦ metricSymbol G α β (v j)) =
      fun i ↦ metricSymbol (pull G J) (α ᵥ* J) (conj ((conj β) ᵥ* J))
        (columnPull C J v i) := by
  funext i
  change (∑ j, C i j • back J (metricSymbol G α β (v j))) =
    metricSymbol (pull G J) (α ᵥ* J) (conj ((conj β) ᵥ* J))
      (∑ j, C i j • back J (v j))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, back_metricSymbol G J hG hJ]


/-- A simultaneous change in chosen normal coordinates has exterior matrix
`Bsource⁻¹ * J * Btarget`; the coefficient matrix keeps its original direction. -/
theorem columnPull_normalFrames (C : Matrix (Fin s) (Fin r) ℂ)
    (J Bsource Btarget : Mat n) (hBsource : IsUnit Bsource)
    (v : Fin r → Alg n) :
    columnPull (1 : Matrix (Fin s) (Fin s) ℂ) Btarget (columnPull C J v) =
      columnPull C (Bsource⁻¹ * J * Btarget)
        (columnPull (1 : Matrix (Fin r) (Fin r) ℂ) Bsource v) := by
  rw [columnPull_comp, columnPull_comp]
  have hi : Bsource * Bsource⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Bsource ((Matrix.isUnit_iff_isUnit_det _).mp hBsource)
  simp [← Matrix.mul_assoc, hi]


/-- The metric symbol is exactly the value of the actual first-order
Dolbeault and adjoint coefficients on each local column. -/
theorem metricSymbol_eq_local {Ω : Opens (H n)} {z : H n} {φ : H n → ℝ}
    {ξ : Fin (n * 2) → ℂ} (G : BaseMetric Ω) (Γ : Square Ω r)
    (hz : z ∈ Ω) (hd : DifferentiableAt ℝ φ z)
    (he : ∀ i, ξ i = fderiv ℝ (Complex.ofReal ∘ φ) z (axisR i))
    (u : Column Ω r) :
    (fun l ↦ metricSymbol (G.m z) (dualSide .hol 1 φ z)
      (dualSide .anti 1 φ z) (value z u l)) =
      value z ((antiFirst Ω r).total ξ u + (daggerFirst G Γ).total ξ u) := by
  funext l
  rw [map_add, Pi.add_apply, value_anti hz hd he, value_dagger G Γ hz hd he]
  rfl

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} (b : A.Pure n)

set_option backward.isDefEq.respectTransparency false in
/-- The metric in the target display is the pullback of the metric in the
source display along the actual holomorphic transition. -/
theorem fixedDisplay_metric_change (g : Fundamental.Metric b) (i j x : X)
    (hi : x ∈ (fixedDisplay b P i).base) (hj : x ∈ (fixedDisplay b P j).base) :
    ((fixedDisplay b P i).baseMetric g).m ((fixedDisplay b P i).e x) =
      pull (((fixedDisplay b P j).baseMetric g).m ((fixedDisplay b P j).e x))
        (displayJacobian (fixedDisplay b P i) (fixedDisplay b P j) x) := by
  let a := fixedDisplay b P i
  let d := fixedDisplay b P j
  have hz : a.e x ∈ (Atlas.Pure.between a.e d.e).source :=
    Atlas.Pure.at_point (a.source hi) (d.source hj)
  change baseEntries g a.e (a.e x) =
    pull (baseEntries g d.e (d.e x)) (Jacobian.hol (a.coords d) (a.e x))
  rw [baseEntries_eq, baseEntries_eq]
  have hm := b.matrix_change g.val a.admitted d.admitted hz
  change b.matrixIn g.val a.e (a.e x) =
    pull (b.matrixIn g.val d.e (d.e (a.e.symm (a.e x))))
      (Jacobian.hol (d.e ∘ a.e.symm) (a.e x)) at hm
  simpa only [a.e.left_inv (a.source hi)] using hm

set_option backward.isDefEq.respectTransparency false in
/-- The actual simultaneous display change intertwines the metric symbol,
when its holomorphic and antiholomorphic arguments are pulled back. -/
theorem fixedDisplay_metricSymbol_change (g : Fundamental.Metric b) (i j x : X)
    (hi : x ∈ (fixedDisplay b P i).base) (hj : x ∈ (fixedDisplay b P j).base)
    (α β : H n) (v : Fin r → Alg n) :
    let a := fixedDisplay b P i
    let d := fixedDisplay b P j
    let J := displayJacobian a d x
    displayColumnPull a d x (fun k ↦ metricSymbol ((d.baseMetric g).m (d.e x)) α β (v k)) =
      fun k ↦ metricSymbol ((a.baseMetric g).m (a.e x)) (α ᵥ* J)
        (conj ((conj β) ᵥ* J)) (displayColumnPull a d x v k) := by
  dsimp only
  have hpos := ((fixedDisplay b P j).baseMetric g).pos
    ((fixedDisplay b P j).e x) ((fixedDisplay b P j).to_domain hj)
  have hu := fixedDisplayJacobian_isUnit b i j x hi hj
  have hdet : (displayJacobian (fixedDisplay b P i) (fixedDisplay b P j) x).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  rw [fixedDisplay_metric_change b g i j x hi hj]
  exact columnPull_metricSymbol _ _ _ hpos hdet α β v

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The actual parity transition in two normal frames uses the induced
matrix `Bsource⁻¹ * J * Btarget`. -/
theorem normalParityCoordinates_transition {δ : ℕ} (hδ : δ < 2)
    (i j x : X) (hi : x ∈ (fixedDisplay b P i).base)
    (hj : x ∈ (fixedDisplay b P j).base) (w : Model n r δ)
    (Gtarget Gsource Btarget Bsource : Mat n)
    (etarget : pull Gtarget Btarget = 1) (esource : pull Gsource Bsource = 1) :
    let a := fixedDisplay b P i
    let d := fixedDisplay b P j
    let J : Mat n := Jacobian.hol (a.coords d) (a.e x)
    let C : Matrix (Fin r) (Fin r) ℂ := fun k l ↦ a.coefficient d k l x
    (normalParityCoordinates hδ Gtarget Btarget etarget
      (productTransition b P 0 (degree δ) i j x w)).val =
      columnPull C (Bsource⁻¹ * J * Btarget)
        (normalParityCoordinates hδ Gsource Bsource esource w).val := by
  dsimp only
  change backColumns Btarget (parityCoordinates hδ
    (productTransition b P 0 (degree δ) i j x w)).val =
      columnPull _ _ (backColumns Bsource (parityCoordinates hδ w).val)
  rw [parityCoordinates_transition b hδ i j x hi hj w]
  rw [← columnPull_oneCoeff, ← columnPull_oneCoeff]
  exact columnPull_normalFrames _ _ Bsource Btarget (isUnit_of_pull_one esource) _


end ComplexGeometry.DolParityTransition
