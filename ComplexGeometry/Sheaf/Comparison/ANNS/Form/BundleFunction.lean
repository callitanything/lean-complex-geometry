module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Bundle
import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.FunctionComparison
import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.FunctionForms

/-!
# Bundle values in degree zero

For `p = 0` the comparison for `Ω⁰ ⊗ N` is the earlier comparison for `N`,
as a map, through the isomorphism that multiplies a section by a function.
-/

public noncomputable section

open scoped ContDiff Manifold TensorProduct
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII.Ringed ANNS.ChapterII.Ringed.RankDescent
open HolBundle HolBundle.Presentation
open ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite HolomorphicModule HolomorphicForm

namespace ComplexGeometry.ANNSComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
variable {r : ℕ} (hf : HasLocalFrames N r)

/-- A function as a form of degree zero is the function times the unit form. -/
private theorem omegaIso_inv_zeroSections (U : Opens M) (g : HolomorphicFunction E U) (y : U) :
    (Tangent.forms (pure E M e) 0).data.predicate.ev
      ((omegaIso E M e 0).inv.val.app (op U) (zeroSectionsEquiv U g)) y =
        g y • (Tangent.forms (pure E M e) 0).data.predicate.ev (omegaUnit (pure E M e) U) y := by
  apply (exteriorPower.zeroEquiv ℂ _).injective
  rw [map_smul,omegaUnit_value,smul_eq_mul,mul_one]
  exact (formModelEquiv_zero e _ (fun i : Fin 0 ↦ i.elim0)).symm.trans
    (DFunLike.congr_fun (omegaIso_inv_app E M e 0 U (zeroSectionsEquiv U g) y)
      (fun i : Fin 0 ↦ i.elim0))

/-- On products of sections the two coefficient maps agree. -/
private theorem coefficientZeroIso_functionForm (U : Opens M) (g : HolomorphicFunction E U)
    (b : onOpen N U) :
    (functionFormCoefficients E M e N hf).hom.val.app (op U)
      ((coefficientZeroIso N).hom.val.app (op U) (formTensor (zeroSectionsEquiv U g) b)) =
    (bundleFormCoefficients E M e 0 N hf).hom.val.app (op U)
      (formTensor (zeroSectionsEquiv U g) b) := by
  let F := framedBundle E M e N hf
  let J := framedBundleIso E M e N hf
  let k := (functionsEquiv E M e U).symm g
  let b' : (changeBase E M e N).val.obj (op U) := b
  apply (Tangent.valued (pure E M e) 0 F).data.predicate.ext
  intro y
  rw [bundleFormCoefficients_formTensor,omegaIso_inv_zeroSections]
  have h₁ : (coefficientZeroIso N).hom.val.app (op U) (formTensor (zeroSectionsEquiv U g) b) =
      k • b' := by
    refine (coefficientZeroIso_formTensor N g b).trans ?_
    change g • b = functionsEquiv E M e U ((functionsEquiv E M e U).symm g) • b
    rw [RingEquiv.apply_symm_apply]
  have h₂ : J.hom.val.app (op U) (k • b') = k • J.hom.val.app (op U) b' :=
    (J.hom.val.app (op U)).hom.map_smul k b'
  refine (congrArg (fun c ↦ (Tangent.valued (pure E M e) 0 F).data.predicate.ev
    ((Tangent.omegaWithZero (pure E M e) F).inv.val.app (op U) (J.hom.val.app (op U) c)) y) h₁).trans ?_
  refine (omegaWithZero_inv_value (pure E M e) F (J.hom.val.app (op U) (k • b')) y).trans ?_
  have hk : k.val y = g y :=
    congrArg (fun f : HolomorphicFunction E U ↦ f y) ((functionsEquiv E M e U).apply_symm_apply g)
  have h₃ : F.data.predicate.ev (J.hom.val.app (op U) (k • b')) y =
      g y • F.data.predicate.ev (J.hom.val.app (op U) b') y :=
    (congrArg (fun c ↦ F.data.predicate.ev c y) h₂).trans
      ((F.data.predicate.ev_smul k (J.hom.val.app (op U) b') y).trans
        (congrArg (· • F.data.predicate.ev (J.hom.val.app (op U) b') y) hk))
  exact (congrArg (_ ⊗ₜ[ℂ] ·) h₃).trans (TensorProduct.smul_tmul _ _ _).symm

/-- The coefficients for `p = 0` are those given by functions. -/
theorem bundleFormCoefficients_zero :
    (SheafOfModules.restrictScalars (structureIso E M e).hom).mapIso (coefficientZeroIso N) ≪≫
      functionFormCoefficients E M e N hf = bundleFormCoefficients E M e 0 N hf := by
  apply Iso.ext
  apply changeBase_moduleTensor_hom_ext E M e (A := moduleSheaf E M 0) (B := N)
  intro U w b
  let w' : HolomorphicForm.sections E 0 U := w
  obtain ⟨g,hg⟩ := (zeroSectionsEquiv (E := E) U).surjective w'
  have h := coefficientZeroIso_functionForm E M e N hf U g b
  rw [hg] at h
  exact h

variable [T2Space M] [CompactSpace M]

/-- For `p = 0` the comparison for `Ω⁰ ⊗ N` is the earlier one for `N`. -/
theorem bundleDolbeaultEquiv_zero (q : ℕ)
    (v : Dolbeault.Dol (framedBundle E M e N hf).data 0 q) :
    moduleCohomologyMap q (coefficientZeroIso N).hom (bundleDolbeaultEquiv E M e 0 N hf q v) =
      dolbeaultEquiv E M e N hf q v := by
  have h := moduleCohomologyMap_encodedEquiv E M e
    (Tangent.omegaEncoding (pure E M e) 0 (framedBundle E M e N hf))
    (coefficientZeroIso N) (functionFormCoefficients E M e N hf) q v
  rw [bundleFormCoefficients_zero] at h
  exact h.trans (LinearEquiv.congr_fun (formDolbeaultEquiv_function E M e N hf q) v)

end ComplexGeometry.ANNSComparison
