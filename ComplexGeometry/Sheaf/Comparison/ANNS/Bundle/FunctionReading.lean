module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.FunctionForms
public import ANNS.ChapterIII.DolbeaultUnderlying

/-!
# Reading a function as a form

The encoding by holomorphic forms and the encoding by functions give the
same smooth form on every coordinate display.
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold TensorProduct
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry TopologicalSpace CategoryTheory Opposite
open HolBundle HolBundle.Presentation ANNS.ChapterII ANNS.ChapterII.Ringed.Descent.Frame

namespace ComplexGeometry.ANNSComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n r : ℕ} (h : A.Pure n)

/-- The empty product of covectors is read as the constant form one. -/
theorem readAt_eq_one (a : Chart X) (x : X) (w : (Tangent.forms h 0).V x)
    (hw : exteriorPower.zeroEquiv ℂ _ w = 1) : Tangent.readAt h 0 a x w = 1 := by
  have he : exteriorPower.map 0 ((Tangent.cotangent h).data.read x x) w =
      exteriorPower.ιMulti ℂ 0 (fun i : Fin 0 ↦ i.elim0) := by
    apply (exteriorPower.zeroEquiv ℂ _).injective
    rw [exteriorPower.zeroEquiv_ιMulti]
    exact (LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality _) w).trans hw
  change Bidegree.back _ (Tangent.exteriorRead h 0 x x w) = 1
  rw [Tangent.exteriorRead_eq h x (h.mem x),he,Bidegree.WithFrame.includeHol_pure,Bidegree.word_zero,map_one]

variable (E : Object A r) {U : Opens X}

theorem read_function_forms (s : sec E.sheaf U) (a : E.data.Display) (y : U) (i : Fin r) :
    (Tangent.omegaEncoding h 0 E).read a y.val ((Tangent.valued h 0 E).data.predicate.ev
      ((Tangent.omegaWithZero h E).inv.val.app (op U) s) y) i =
        E.data.functionEncoding.read a y.val (E.data.predicate.ev s y) i := by
  rw [omegaWithZero_inv_value]
  change Tangent.readAt h 0 a.chart y.val (a.extract y.val i _) =
    Bidegree.WithFrame.unitForm a.dim (a.frame.read y.val (E.data.predicate.ev s y) i)
  rw [a.extract_pure,map_smul,readAt_eq_one h a.chart y.val _ (omegaUnit_value h y),
    Bidegree.WithFrame.unitForm_apply]

variable [T2Space X] [SigmaCompactSpace X]

theorem encode_function_forms (s : sec E.sheaf U) :
    Dolbeault.encode h (Tangent.omegaEncoding h 0 E) U ((Tangent.valued h 0 E).data.fromSheaf U
      ((Tangent.omegaWithZero h E).inv.val.app (op U) s)) =
        Dolbeault.encode h E.data.functionEncoding U (E.data.fromSheaf U s) := by
  let := h.charted
  let := h.real ∞
  apply VectorResolution.read_injective (Dolbeault.diagramA E.data h 0) U
  rw [Dolbeault.read_encode,Dolbeault.read_encode]
  apply Form.point_ext
  intro a x hx hu i
  rw [Encoding.toForm_apply _ _ a hx hu,Encoding.toForm_apply _ _ a hx hu]
  exact read_function_forms h E s a ⟨x,hu⟩ i

/-- The two maps from sections to closed forms agree as maps of sheaves. -/
theorem additiveIso_function_forms :
    (SheafOfModules.toSheaf _).map (Tangent.omegaWithZero h E).inv ≫
      (Dolbeault.additiveIso h (Tangent.omegaEncoding h 0 E)).hom =
        (Dolbeault.additiveIso h E.data.functionEncoding).hom := by
  ext U s
  exact encode_function_forms h E (U := U.unop) s

end ComplexGeometry.ANNSComparison
