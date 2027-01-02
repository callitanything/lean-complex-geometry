module

import ComplexGeometry.Analysis.Dolbeault.ParitySymbol
public import ComplexGeometry.Analysis.Dolbeault.FirstJet
public import ComplexGeometry.Analysis.Dolbeault.ParityCoordinates
import ComplexGeometry.Analysis.Dolbeault.FirstOrderSymbol
import ComplexGeometry.Analysis.Dolbeault.LocalSymbol

/-! # Invertibility of the actual Dolbeault section commutator -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open HolBundle.Presentation.Hodge.DisplayProbe
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.OneOne
open ComplexGeometry.DolCoordinates ComplexGeometry.DolParityCoordinates
open ComplexGeometry.DolFirstOrder
open scoped Classical ContDiff Manifold

namespace ComplexGeometry.DolParitySymbol

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {n r : ℕ} {A : Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} {b : A.Pure n}
  (g : Fundamental.Metric b) (h : P.Metric)
  {f : X → ℝ} (hf : P.SmoothOn ⊤ (Complex.ofReal ∘ f))
  {Fe Fo : Type} [NormedAddCommGroup Fe] [NormedSpace ℂ Fe]
  [NormedAddCommGroup Fo] [NormedSpace ℂ Fo]
  (ee : Fe ≃L[ℂ] Model n r 0) (eo : Fo ≃L[ℂ] Model n r 1)
  (x : X)
  (hne : fderiv ℝ (f ∘ (fixedDisplay b P x).e.symm) ((fixedDisplay b P x).e x) ≠ 0)

include hne in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The section commutator at a point is an equivalence on fibers when the
real scalar has nonzero differential in the distinguished display. -/
theorem exists_section_commutator_equiv :
    ∃ T : Fe ≃ₗ[ℂ] Fo, ∀ s : smoothSections b P 0 (degree 0) ee,
      (sectionOperator b P g h 0 ee eo
        (DolFirstJet.scalarSection (b := b) P 0 ee hf s)).val x -
        (Complex.ofReal (f x)) • (sectionOperator b P g h 0 ee eo s).val x =
      T (s.val x) := by
  let a : P.Inside ⊤ := ⟨fixedDisplay b P x, le_top⟩
  let z := a.val.e x
  have ha : x ∈ a.val.base := fixedDisplay_mem b P x
  have hz : z ∈ a.val.domain := a.val.to_domain ha
  obtain ⟨B, _, he⟩ := ANNS.ChapterIII.OneOne.formula_97 ((a.val.baseMetric g).pos z hz)
  have hd : DifferentiableAt ℝ (f ∘ a.val.e.symm) z :=
    (real_read_derivatives hf a hz).1
  let G := (a.val.baseMetric g).m z
  let E : Fe ≃ₗ[ℂ] DolbeaultSymbol.paritySpace n r 0 :=
    ee.toLinearEquiv.trans (normalParityCoordinates (by decide : 0 < 2) G B he)
  let O : Fo ≃ₗ[ℂ] DolbeaultSymbol.paritySpace n r 1 :=
    eo.toLinearEquiv.trans (normalParityCoordinates (by decide : 1 < 2) G B he)
  let S : DolbeaultSymbol.paritySpace n r 0 ≃ₗ[ℂ] DolbeaultSymbol.paritySpace n r 1 :=
    DolbeaultSymbol.normalParityEquiv (a.val.baseMetric g) B he hd hne
  refine ⟨(E.trans S).trans O.symm, ?_⟩
  intro s
  apply O.injective
  rw [map_sub, map_smul]
  change O ((sectionOperator b P g h 0 ee eo
    (DolFirstJet.scalarSection (b := b) P 0 ee hf s)).val x) -
      (Complex.ofReal (f x)) • O ((sectionOperator b P g h 0 ee eo s).val x) =
    O (O.symm (S (E (s.val x))))
  rw [O.apply_symm_apply]
  apply Subtype.ext
  have hc := section_operator_normal_commutator g h hf ee eo s x B he
  change _ = DolbeaultSymbol.parityOperator
    (dualSide .anti B (f ∘ a.val.e.symm) z) (E (s.val x)).val at hc
  exact hc

end ComplexGeometry.DolParitySymbol
