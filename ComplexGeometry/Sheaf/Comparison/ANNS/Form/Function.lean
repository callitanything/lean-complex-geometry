module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Dolbeault
import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.FunctionComparison
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.ScalarForms
public import ComplexGeometry.Sheaf.HolomorphicForm.DegreeZero
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.EncodingNaturality

/-!
# Scalar forms of type (0,q) and the structure sheaf

For `p = 0` the comparison of scalar forms is the comparison that reads
sections of the trivial line as functions, with constant one.
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII.Ringed.Descent.Frame
open HolBundle HolBundle.Presentation
open ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite

namespace ComplexGeometry.ANNSComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

/-- Holomorphic functions as sections of the trivial line. -/
def functionLineIso : changeBase E M e (SheafOfModules.unit (holomorphicStructureSheaf E M)) ≅
    (HolBundle.Line.trivial (coordinateAtlas E M e)).sheaf :=
  (SheafOfModules.restrictScalars (structureIso E M e).hom).mapIso (HolomorphicForm.zeroIso E M) ≪≫
    (omegaIso E M e 0).symm ≪≫ zeroLineIso (pure E M e)

/-- The single coordinate of the section is the function. -/
theorem functionLineIso_value (U : Opens M) (f : HolomorphicFunction E U) (y : U) (i : Fin 1) :
    (show Fin 1 → ℂ from (HolBundle.Line.trivial (coordinateAtlas E M e)).data.predicate.ev
      ((functionLineIso E M e).hom.val.app (op U) f) y) i = f y := by
  let w := (omegaIso E M e 0).inv.val.app (op U) (HolomorphicForm.zeroSectionsEquiv U f)
  have h₀ : (functionLineIso E M e).hom.val.app (op U) f =
      (zeroLineIso (pure E M e)).hom.val.app (op U) w :=
    congrArg (fun s ↦ (zeroLineIso (pure E M e)).hom.val.app (op U)
      ((omegaIso E M e 0).inv.val.app (op U) s)) (HolomorphicForm.zeroIso_hom_app U f)
  have h₁ := omegaIso_inv_app E M e 0 U (HolomorphicForm.zeroSectionsEquiv U f) y
  have h₂ := zeroLineIso_value (pure E M e) w y
  have hz : exteriorPower.zeroEquiv ℂ _
      ((Tangent.forms (pure E M e) 0).data.predicate.ev w y) = f y :=
    (formModelEquiv_zero e _ (fun i : Fin 0 ↦ i.elim0)).symm.trans
      (DFunLike.congr_fun h₁ (fun i : Fin 0 ↦ i.elim0))
  rw [h₀,h₂]
  change exteriorPower.zeroEquiv ℂ _ ((Tangent.forms (pure E M e) 0).data.predicate.ev w y) *
    (show Fin 1 → ℂ from (HolBundle.Line.trivial (coordinateAtlas E M e)).data.predicate.ev
      (lineUnit (coordinateAtlas E M e) U) y) i = f y
  rw [lineUnit_value,mul_one,hz]

variable [T2Space M] [CompactSpace M]

theorem encodedSheafMap_scalar_zero :
    (encodedSheafMap E M e (Tangent.omegaEncoding (pure E M e) 0
      (HolBundle.Line.trivial (coordinateAtlas E M e))) (scalarFormCoefficients E M e 0)).hom =
    (encodedSheafMap E M e (HolBundle.Line.trivial (coordinateAtlas E M e)).data.functionEncoding
      ((omegaIso E M e 0).symm ≪≫ zeroLineIso (pure E M e))).hom := by
  have h : scalarFormCoefficients E M e 0 = ((omegaIso E M e 0).symm ≪≫ zeroLineIso (pure E M e)) ≪≫
      (Tangent.omegaWithZero (pure E M e) (HolBundle.Line.trivial (coordinateAtlas E M e))).symm := by
    apply Iso.ext
    exact (congrArg ((omegaIso E M e 0).inv ≫ ·) (omegaTrivial_inv_zero (pure E M e))).trans
      (Category.assoc _ _ _).symm
  rw [h]
  exact encodedSheafMap_function E M e _ _

/-- For `p = 0`, through `zeroIso`, the comparison of scalar forms is the
comparison by functions on the trivial line. By `encodedEquiv_function` the
map `dolbeaultEquiv` is the same construction for the bundle recovered from
local frames. Equality with that map is not asserted, since the two bundles
are only isomorphic. -/
theorem scalarDolbeaultEquiv_zero (q : ℕ)
    (v : Dolbeault.Dol (HolBundle.Line.trivial (coordinateAtlas E M e)).data 0 q) :
    scalarDolbeaultEquiv E M e 0 q v =
      moduleCohomologyMap q (HolomorphicForm.zeroIso E M).hom
        (encodedEquiv E M e _ (SheafOfModules.unit (holomorphicStructureSheaf E M))
          (HolBundle.Line.trivial (coordinateAtlas E M e)).data.functionEncoding
          (functionLineIso E M e) q v) := by
  have h := encodedEquiv_congr E M e _ _ _ _ (encodedSheafMap_scalar_zero E M e) q
  refine (LinearEquiv.congr_fun h v).trans ?_
  exact (moduleCohomologyMap_encodedEquiv E M e _ (HolomorphicForm.zeroIso E M)
    ((omegaIso E M e 0).symm ≪≫ zeroLineIso (pure E M e)) q v).symm

end ComplexGeometry.ANNSComparison
