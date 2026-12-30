module

public import ComplexGeometry.Analysis.Dolbeault.FirstOrderBridge
public import ComplexGeometry.Analysis.Dolbeault.LocalSymbol

/-! # The normal-coframe symbol of the actual Dolbeault commutator -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe
open HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
open ANNS.ChapterIII.Bidegree.WithFrame.Connection
open ANNS.ChapterIII.Bidegree.FiberHodge ANNS.ChapterIII.OneOne
open scoped ContDiff Manifold Classical ComplexConjugate

namespace ComplexGeometry.DolFirstOrder

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {n r : ℕ} {A : Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} {b : A.Pure n}
  (g : Fundamental.Metric b) (h : P.Metric)
  {q : ℕ} {f : X → ℝ} (hf : P.SmoothOn ⊤ (Complex.ofReal ∘ f))
  (a : P.Inside ⊤) (v : P.Form ⊤ 0 (q+1))
  {z : H a.val.dim} (hz : z ∈ a.val.domain)

include hz in
omit [T2Space X] [CompactSpace X] in
/-- The real coordinate representative has the same derivative as the scalar read. -/
theorem real_read_derivatives :
    DifferentiableAt ℝ (f ∘ a.val.e.symm) z ∧
      fderiv ℝ (hf.read a).val z = fderiv ℝ (Complex.ofReal ∘ f ∘ a.val.e.symm) z := by
  have hevent : (hf.read a).val =ᶠ[nhds z] (Complex.ofReal ∘ f ∘ a.val.e.symm) := by
    filter_upwards [a.val.domain.isOpen.mem_nhds hz] with y hy
    exact hf.read_eq a hy
  have hcomplex : DifferentiableAt ℝ (Complex.ofReal ∘ f ∘ a.val.e.symm) z :=
    ((scalar_smooth (hf.read a) hz).differentiableAt (by simp)).congr_of_eventuallyEq hevent.symm
  have hreal := Complex.reCLM.differentiableAt.comp z hcomplex
  refine ⟨?_, hevent.fderiv_eq⟩
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using hreal

include hz in
/-- In a normal coframe, the commutator of the actual two form operators is
exterior multiplication minus contraction, evaluated on the same input column. -/
theorem normal_form_commutator (B : Mat a.val.dim)
    (e : pull ((a.val.baseMetric g).m z) B = 1) (l : Fin r) :
    let φ : H a.val.dim → ℝ := f ∘ a.val.e.symm
    back B (value z
      (column a (P.dbar ⊤ 0 (q+1) (hf.mul v)) +
       column a (Hodge.dagger g h 0 q (hf.mul v)) -
       (hf.read a).val z •
        (column a (P.dbar ⊤ 0 (q+1) v) + column a (Hodge.dagger g h 0 q v))) l) =
      (symbolPlus .anti (dualSide .anti B φ z) -
       symbolMinus .anti (dualSide .anti B φ z)) (back B (value z (column a v) l)) := by
  let φ : H a.val.dim → ℝ := f ∘ a.val.e.symm
  have hread := real_read_derivatives hf a hz
  have hd : DifferentiableAt ℝ φ z := hread.1
  let ξ : Fin (a.val.dim * 2) → ℂ := fun i ↦ fderiv ℝ (hf.read a).val z (axisR i)
  have he : ∀ i, ξ i = fderiv ℝ (Complex.ofReal ∘ φ) z (axisR i) := by
    intro i
    exact congrArg (fun d : H a.val.dim →L[ℝ] ℂ ↦ d (axisR i)) hread.2
  have hsum : value z
      (column a (P.dbar ⊤ 0 (q+1) (hf.mul v)) +
       column a (Hodge.dagger g h 0 q (hf.mul v)) -
       (hf.read a).val z •
        (column a (P.dbar ⊤ 0 (q+1) v) + column a (Hodge.dagger g h 0 q v))) =
      value z ((antiFirst a.val.domain r).total ξ (column a v) +
        (daggerFirst (a.val.baseMetric g) (h.Γ a.val)).total ξ (column a v)) := by
    simp only [map_sub, map_add, map_smul, First.total, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sum]
    rw [dbar_mul_value hf a v hz, dagger_mul_value g h hf a v hz]
    dsimp only [ξ]
    simp only [smul_add]
    abel
  change back B (value z _ l) = _
  rw [hsum]
  exact ComplexGeometry.DolbeaultSymbol.normal_local_symbol (a.val.baseMetric g) (h.Γ a.val)
    B e hz hd he (column a v) l

include hz in
omit [T2Space X] [CompactSpace X] in
/-- At degree zero the lowering part is absent, and the commutator is wedge. -/
theorem normal_form_commutator_zero (v₀ : P.Form ⊤ 0 0) (B : Mat a.val.dim) (l : Fin r) :
    let φ : H a.val.dim → ℝ := f ∘ a.val.e.symm
    back B (value z
      (column a (P.dbar ⊤ 0 0 (hf.mul v₀)) -
       (hf.read a).val z • column a (P.dbar ⊤ 0 0 v₀)) l) =
      symbolPlus .anti (dualSide .anti B φ z) (back B (value z (column a v₀) l)) := by
  let φ : H a.val.dim → ℝ := f ∘ a.val.e.symm
  have hread := real_read_derivatives hf a hz
  have hd : DifferentiableAt ℝ φ z := hread.1
  let ξ : Fin (a.val.dim * 2) → ℂ := fun i ↦ fderiv ℝ (hf.read a).val z (axisR i)
  have he : ∀ i, ξ i = fderiv ℝ (Complex.ofReal ∘ φ) z (axisR i) := by
    intro i
    exact congrArg (fun d : H a.val.dim →L[ℝ] ℂ ↦ d (axisR i)) hread.2
  have hsum : value z (column a (P.dbar ⊤ 0 0 (hf.mul v₀)) -
      (hf.read a).val z • column a (P.dbar ⊤ 0 0 v₀)) =
      value z ((antiFirst a.val.domain r).total ξ (column a v₀)) := by
    simp only [map_sub, map_smul, First.total, LinearMap.sum_apply, LinearMap.smul_apply, map_sum]
    rw [dbar_mul_value hf a v₀ hz]
    dsimp only [ξ]
    abel
  change back B (value z _ l) = _
  rw [hsum, value_anti hz hd he, back_symbol]


end ComplexGeometry.DolFirstOrder
