module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.SheafIso
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.FormHarmonic
public import ComplexGeometry.Sheaf.Comparison.ANNS.TensorBaseChange
public import ComplexGeometry.Sheaf.HolomorphicForm.Coefficients

/-!
# Dolbeault cohomology of forms with values in a bundle

On a compact Hausdorff complex manifold let `N` be a module with local frames
of fixed rank. Smooth forms of type `(p,q)` with values in the bundle
recovered from these frames compute the cohomology in degree `q` of `Ωᵖ ⊗ N`.
No isomorphism of coefficients is assumed.
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold TensorProduct
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII.Ringed ANNS.ChapterII.Ringed.RankDescent
open HolBundle HolBundle.Presentation
open ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite HolomorphicModule HolomorphicForm

namespace ComplexGeometry.ANNSComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (p : ℕ)
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
variable {r : ℕ} (hf : HasLocalFrames N r)

/-- The coefficients of forms with values in the bundle of `N`. -/
def bundleFormCoefficients :
    FormCoefficients E M e (framedBundle E M e N hf) (coefficientSheaf p N) p :=
  (baseChangeTensorIso E M e (moduleSheaf E M p) N).symm ≪≫
    (Modules.tensor (X := InternalHom.space (coordinateAtlas E M e).functions)
      (changeBase E M e N)).mapIso (omegaIso E M e p).symm ≪≫
    (RankDescent.tensorSecond (X := InternalHom.space (coordinateAtlas E M e).functions)
      (Tangent.omega (pure E M e) p)).mapIso (framedBundleIso E M e N hf) ≪≫
    Tangent.omegaTensor (pure E M e) p (framedBundle E M e N hf)

/-- A product `w ⊗ b` is sent to the tensor product of the values. -/
theorem bundleFormCoefficients_formTensor (U : Opens M) (w : HolomorphicForm.sections E p U)
    (b : onOpen N U) (y : U) :
    (Tangent.valued (pure E M e) p (framedBundle E M e N hf)).data.predicate.ev
      ((bundleFormCoefficients E M e p N hf).hom.val.app (op U) (formTensor w b)) y =
    (Tangent.forms (pure E M e) p).data.predicate.ev ((omegaIso E M e p).inv.val.app (op U) w) y
      ⊗ₜ[ℂ] (framedBundle E M e N hf).data.predicate.ev
        ((framedBundleIso E M e N hf).hom.val.app (op U) b) y := by
  let X := InternalHom.space (coordinateAtlas E M e).functions
  let F := framedBundle E M e N hf
  let w' : (Tangent.omega (pure E M e) p).val.obj (op U) := (omegaIso E M e p).inv.val.app (op U) w
  let b' : F.sheaf.val.obj (op U) := (framedBundleIso E M e N hf).hom.val.app (op U) b
  let T := Tangent.omegaTensor (pure E M e) p F
  let G := (RankDescent.tensorSecond (X := X) (Tangent.omega (pure E M e) p)).map
    (framedBundleIso E M e N hf).hom
  let H := (Modules.tensor (X := X) (changeBase E M e N)).map (omegaIso E M e p).inv
  have h₁ := baseChangeTensorIso_inv_sectionTensor E M e (moduleSheaf E M p) N U w b
  have h₂ := pureTensor_first (X := X) (N := changeBase E M e N) (omegaIso E M e p).inv
    (U := U) w b
  have h₃ := pureTensor_second (X := X) (framedBundleIso E M e N hf).hom (U := U) w' b
  have h : (bundleFormCoefficients E M e p N hf).hom.val.app (op U) (formTensor w b) =
      T.hom.val.app (op U) (pureTensor (X := X) w' b') :=
    (congrArg (fun t ↦ T.hom.val.app (op U) (G.val.app (op U) (H.val.app (op U) t))) h₁).trans
      ((congrArg (fun t ↦ T.hom.val.app (op U) (G.val.app (op U) t)) h₂).trans
        (congrArg (T.hom.val.app (op U)) h₃))
  rw [h]
  exact Tensor.iso_pure (Tangent.forms (pure E M e) p).data F.data w' b' y

variable [T2Space M] [CompactSpace M] (q : ℕ)

/-- Classes of forms of type `(p,q)` with values in the bundle of `N` are the
cohomology in degree `q` of `Ωᵖ ⊗ N`. -/
def bundleDolbeaultEquiv : Dolbeault.Dol (framedBundle E M e N hf).data p q ≃ₗ[ℂ]
    moduleCohomology (coefficientSheaf p N) q :=
  formDolbeaultEquiv E M e (bundleFormCoefficients E M e p N hf) q

variable {N} in
include hf in
theorem finiteDimensional_coefficientSheaf_cohomology :
    FiniteDimensional ℂ (moduleCohomology (coefficientSheaf p N) q) := by
  let c : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  exact (bundleFormCoefficients E M c p N hf).finiteDimensional_cohomology E M c q

variable {N p q} in
include hf in
/-- The cohomology vanishes when either degree exceeds the dimension. -/
theorem subsingleton_coefficientSheaf_cohomology
    (h : Module.finrank ℂ E < p ∨ Module.finrank ℂ E < q) :
    Subsingleton (moduleCohomology (coefficientSheaf p N) q) := by
  let c : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  exact (bundleFormCoefficients E M c p N hf).subsingleton_cohomology E M c h

/-- Every class has a unique harmonic representative for metrics on the
manifold and on the bundle. -/
theorem existsUnique_bundleHarmonic (g : Fundamental.Metric (pure E M e))
    (h : (framedBundle E M e N hf).data.Metric)
    (u : moduleCohomology (coefficientSheaf p N) q) :
    ∃! v : Hodge.harmonic g h p q,
      bundleDolbeaultEquiv E M e p N hf q (Hodge.harmonicToClass g h p q v) = u :=
  existsUnique_formHarmonic E M e g h (bundleFormCoefficients E M e p N hf) q u

end ComplexGeometry.ANNSComparison
