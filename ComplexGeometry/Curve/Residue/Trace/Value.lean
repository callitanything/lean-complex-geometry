module

public import ComplexGeometry.Sheaf.Duality.Evaluation
import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Canonical
public import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.OneVariable
import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Evaluation

/-!
# Canonical sections on a curve as forms

A section of the canonical line on a curve with coefficient `k` in the chart at `z`
is read as the form `k dw`, where `w = e z` is the coordinate obtained from the chart
with the linear coordinate `e`.
-/

@[expose] public noncomputable section

open TopologicalSpace IsManifold CategoryTheory Opposite Set
open scoped ContDiff Manifold
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open HolBundle HolBundle.Presentation RankDescent
open ComplexGeometry ComplexGeometry.ANNSComparison HolomorphicModule SerreDuality

namespace ComplexGeometry.ResidueTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
variable (e : ℂ ≃L[ℂ] (Fin 1 → ℂ))

/-- The display given by the chart at `p`, cut to an open set. -/
def chartDisplay (p : M) (U : Opens M) :
    (Line.trivial (coordinateAtlas ℂ M e)).data.Display :=
  ((Line.trivial (coordinateAtlas ℂ M e)).data.display
    ⟨1,(ANNSComparison.pure ℂ M e).coord p⟩ ((ANNSComparison.pure ℂ M e).admitted p)
      ((Line.trivial (coordinateAtlas ℂ M e)).data.localFrame ())).cut U

theorem mem_chartDisplay {p : M} {U : Opens M} {x : M} :
    x ∈ (chartDisplay M e p U).base ↔ x ∈ (chartAt ℂ p).source ∧ x ∈ U := by
  have h : x ∈ (chartDisplay M e p U).base ↔
      (x ∈ ((ANNSComparison.pure ℂ M e).coord p).source ∧ True) ∧ x ∈ U := Iff.rfl
  rw [h,and_true]
  change x ∈ ((chartAt ℂ p).transHomeomorph e.toHomeomorph).source ∧ _ ↔ _
  rw [OpenPartialHomeomorph.transHomeomorph_source]

/-- The value of a form in the chart at `p` does not depend on the open set to which the
display is cut. -/
theorem point_chartDisplay {p : M} {U : Opens M} {a b : ℕ}
    (τ : (Line.trivial (coordinateAtlas ℂ M e)).data.Form ⊤ a b) {x : M}
    (hx : x ∈ (chartDisplay M e p U).base) (i : Fin 1) :
    Form.point τ (ScalarForm.display (chartDisplay M e p ⊤)) x i =
      Form.point τ (ScalarForm.display (chartDisplay M e p U)) x i := by
  let D := ScalarForm.display ((Line.trivial (coordinateAtlas ℂ M e)).data.display
    ⟨1,(ANNSComparison.pure ℂ M e).coord p⟩ ((ANNSComparison.pure ℂ M e).admitted p)
      ((Line.trivial (coordinateAtlas ℂ M e)).data.localFrame ()))
  exact (Form.point_cut τ D ⊤ hx.1 trivial trivial i).trans
    (Form.point_cut τ D U hx.1 hx.2 trivial i).symm

/-- The value of a canonical section, read as a form. -/
theorem point_canonicalReading {U V : Opens M} (κ : ((canonicalLine ℂ M).restrict U).sections) (p : M)
    {x : M} (hx : x ∈ (chartDisplay M e p V).base) (hu : x ∈ U) (i : Fin 1) :
    Form.point (show FormSheaf.closedSubmodule _ 1 0 U from
      (canonicalReading ℂ M e).hom.val.app (op U) κ).val
        (ScalarForm.display (chartDisplay M e p V)) x i =
      ((canonicalLine ℂ M).restrict U).coeff κ.val p ⟨x,hu⟩ • OneVariable.dw := by
  let b := ANNSComparison.pure ℂ M e
  let C := omegaMatch ℂ M e
  let η : (Tangent.omega b 1).val.obj (op U) := (canonicalIso ℂ M e).inv.val.app (op U) κ
  have hη : C.asLine U η = κ := (matchIso_hom_app C U η).symm.trans
    (congrArg (fun k : changeBase ℂ M e (canonicalLine ℂ M).moduleSheaf ⟶
      changeBase ℂ M e (canonicalLine ℂ M).moduleSheaf ↦ (k.val.app (op U)).hom κ)
        (canonicalIso ℂ M e).inv_hom_id)
  have hv : C.value ((Tangent.forms b 1).data.predicate.ev η) = κ.val := congrArg Subtype.val hη
  refine (FormSheaf.point_omegaTrivial b 1 η (chartDisplay M e p V) hx hu i).trans ?_
  refine (Tangent.readAt_standard b p ((chartDisplay M e p V).source hx) _).trans ?_
  refine (OneVariable.fromCoordinates_one _ C.slot).trans ?_
  have hc := C.chart_value ((Tangent.forms b 1).data.predicate.ev η) p ⟨x,hu⟩
    ((mem_chartDisplay M e).mp hx).1
  exact congrArg (· • OneVariable.dw) (hc.trans (congrArg
    (fun f ↦ ((canonicalLine ℂ M).restrict U).coeff f p ⟨x,hu⟩) hv))

end ComplexGeometry.ResidueTrace
