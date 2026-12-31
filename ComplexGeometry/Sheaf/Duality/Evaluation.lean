module

public import ComplexGeometry.Sheaf.Duality.Pairing
public import ComplexGeometry.Sheaf.Module.Hom.Evaluation
public import ComplexGeometry.Sheaf.Module.Tensor.Assoc
public import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Coefficients
public import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.WedgeSheaf
public import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Evaluation

/-!
# Evaluation of the coefficients of Serre duality

For a locally free `N` the evaluation `N ⊗ (K ⊗ N^∨) → K` is the contraction of
holomorphic forms, when `N`, `K ⊗ N^∨` and `K` are read as holomorphic forms with
values in a bundle, its dual and the trivial line.
-/

@[expose] public noncomputable section

open TopologicalSpace IsManifold CategoryTheory Opposite
open scoped ContDiff Manifold
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open HolBundle HolBundle.Presentation RankDescent
open ComplexGeometry ComplexGeometry.ANNSComparison HolomorphicModule

namespace ComplexGeometry.SerreDuality

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M)) {r : ℕ} (hf : HasLocalFrames N r)

/-- Sections of `N` as holomorphic functions with values in the bundle. -/
abbrev bundleReading : N ≅ FormSheaf.closedFormSheaf E M e (framedBundle E M e N hf).data 0 0 :=
  FormSheaf.coefficientIso E M e (framedBundle E M e N hf).data.functionEncoding
    (framedBundleIso E M e N hf)

/-- Sections of `K ⊗ N^∨` as holomorphic forms with values in the dual bundle. -/
abbrev dualReading : dualCoefficients E M N ≅
    FormSheaf.closedFormSheaf E M e (Dual.bundle (framedBundle E M e N hf).data).data n 0 :=
  FormSheaf.coefficientIso E M e
    (Tangent.omegaEncoding (ANNSComparison.pure E M e) n
      (Dual.bundle (framedBundle E M e N hf).data)) (dualFormCoefficients E M e N hf)

/-- Sections of `K` as holomorphic scalar forms. -/
abbrev canonicalReading : (canonicalLine E M).moduleSheaf ≅
    FormSheaf.closedFormSheaf E M e (Line.trivial (coordinateAtlas E M e)).data n 0 :=
  FormSheaf.coefficientIso E M e
    (Tangent.omegaEncoding (ANNSComparison.pure E M e) n (Line.trivial _))
      (canonicalFormCoefficients E M e)

/-- The value of a linear form, computed over the functions of the coordinate atlas. -/
private theorem structureIso_eval {U : Opens M} (a : onOpen N U) (u : onOpen (moduleDual N) U) :
    (structureIso E M e).hom.hom.app (op U) (InternalHom.eval
      (X := InternalHom.space (coordinateAtlas E M e).functions) (M := changeBase E M e N)
      ((baseChangeDualIso E M e N).inv.val.app (op U) u) le_rfl a) = dualAt u le_rfl a := by
  let φ := (baseChangeDualIso E M e N).inv.val.app (op U) u
  have hφ : (baseChangeDualIso E M e N).hom.val.app (op U) φ = u :=
    congrArg (fun k : changeBase E M e (moduleDual N) ⟶ changeBase E M e (moduleDual N) ↦
      (k.val.app (op U)).hom u) (baseChangeDualIso E M e N).inv_hom_id
  have h := dualAt_baseChangeDualIso E M e N φ le_rfl a
  rw [hφ] at h
  exact h.symm

/-- A product `b ⊗ u` as a form: the form of `b` times the section of the dual bundle
given by `u`. -/
theorem dualFormCoefficients_sectionTensor {U : Opens M}
    (b : onOpen (canonicalLine E M).moduleSheaf U) (u : onOpen (moduleDual N) U) :
    (dualFormCoefficients E M e N hf).hom.val.app (op U) (sectionTensor b u) =
      (Tangent.omegaTensor (ANNSComparison.pure E M e) n
        (Dual.bundle (framedBundle E M e N hf).data)).hom.val.app (op U)
        (pureTensor (X := InternalHom.space (coordinateAtlas E M e).functions) (U := U)
          ((canonicalIso E M e).inv.val.app (op U) b)
          ((Serre.dualSheaf (framedBundleIso E M e N hf)).hom.val.app (op U)
            ((baseChangeDualIso E M e N).inv.val.app (op U) u))) := by
  let G := framedBundle E M e N hf
  let X := InternalHom.space (coordinateAtlas E M e).functions
  let κ : (Tangent.omega (ANNSComparison.pure E M e) n).val.obj (op U) :=
    (canonicalIso E M e).inv.val.app (op U) b
  let φ : (InternalHom.dual (X := X) (changeBase E M e N)).val.obj (op U) :=
    (baseChangeDualIso E M e N).inv.val.app (op U) u
  have hκ : (canonicalIso E M e).hom.val.app (op U) κ = b :=
    congrArg (fun k : changeBase E M e (canonicalLine E M).moduleSheaf ⟶
      changeBase E M e (canonicalLine E M).moduleSheaf ↦ (k.val.app (op U)).hom b)
        (canonicalIso E M e).inv_hom_id
  have hφ : (baseChangeDualIso E M e N).hom.val.app (op U) φ = u :=
    congrArg (fun k : changeBase E M e (moduleDual N) ⟶ changeBase E M e (moduleDual N) ↦
      (k.val.app (op U)).hom u) (baseChangeDualIso E M e N).inv_hom_id
  have h₁ := twistBundleIso_pure E M e N U κ φ
  rw [hκ,hφ] at h₁
  have h₂ : (twistBundleIso E M e N).inv.val.app (op U) (sectionTensor b u) =
      pureTensor (X := X) (U := U) κ φ :=
    (congrArg ((twistBundleIso E M e N).inv.val.app (op U)) h₁.symm).trans
      (congrArg (fun k : Serre.twist (ANNSComparison.pure E M e) (changeBase E M e N) ⟶
        Serre.twist (ANNSComparison.pure E M e) (changeBase E M e N) ↦
          (k.val.app (op U)).hom (pureTensor (X := X) (U := U) κ φ))
            (twistBundleIso E M e N).hom_inv_id)
  refine (congrArg ((Serre.twistSheaf (ANNSComparison.pure E M e)
    (framedBundleIso E M e N hf)).hom.val.app (op U)) h₂).trans ?_
  exact congrArg ((Tangent.omegaTensor (ANNSComparison.pure E M e) n
    (Dual.bundle G.data)).hom.val.app (op U))
      (pureTensor_second (X := X) (Serre.dualSheaf (framedBundleIso E M e N hf)).hom
        (U := U) κ φ)

/-- A multiple of a section of `K` by a function `g` of the coordinate atlas. -/
theorem canonicalFormCoefficients_smul {U : Opens M} (g : (coordinateAtlas E M e).Ring U)
    (b : onOpen (canonicalLine E M).moduleSheaf U) :
    (canonicalFormCoefficients E M e).hom.val.app (op U)
      ((structureIso E M e).hom.hom.app (op U) g • b) =
        (Tangent.omegaTrivial (ANNSComparison.pure E M e) n).inv.val.app (op U)
          (g • (show (Tangent.omega (ANNSComparison.pure E M e) n).val.obj (op U) from
            (canonicalIso E M e).inv.val.app (op U) b)) :=
  congrArg ((Tangent.omegaTrivial (ANNSComparison.pure E M e) n).inv.val.app (op U))
    (map_smul ((canonicalIso E M e).inv.val.app (op U)).hom g
      (show (changeBase E M e (canonicalLine E M).moduleSheaf).val.obj (op U) from b))

set_option maxHeartbeats 400000 in
/-- The evaluation of the coefficients is the contraction of holomorphic forms. -/
theorem dualEvaluation_reading :
    dualEvaluation N (canonicalLine E M).moduleSheaf ≫ (canonicalReading E M e).hom =
      moduleTensorMap (bundleReading E M e N hf).hom (dualReading E M e N hf).hom ≫
        (FormSheaf.contractClosedBilinear E M e
          (Partners.evaluation (framedBundle E M e N hf).data) n 0).lift := by
  refine moduleTensor_triple_ext_right fun U a b u ↦ ?_
  let G := framedBundle E M e N hf
  let X := InternalHom.space (coordinateAtlas E M e).functions
  let κ : (Tangent.omega (ANNSComparison.pure E M e) n).val.obj (op U) :=
    (canonicalIso E M e).inv.val.app (op U) b
  let φ : (InternalHom.dual (X := X) (changeBase E M e N)).val.obj (op U) :=
    (baseChangeDualIso E M e N).inv.val.app (op U) u
  let s : ANNS.ChapterII.Ringed.Descent.Frame.sec G.sheaf U := (framedBundleIso E M e N hf).hom.val.app (op U) a
  let t : ANNS.ChapterII.Ringed.Descent.Frame.sec (Dual.bundle G.data).sheaf U :=
    (Serre.dualSheaf (framedBundleIso E M e N hf)).hom.val.app (op U) φ
  let g : (coordinateAtlas E M e).Ring U := InternalHom.eval φ le_rfl a
  have hw := FormSheaf.wedge_toForm (ANNSComparison.pure E M e) G n s κ t g
    fun y ↦ (FormSheaf.dualSheaf_value G (framedBundleIso E M e N hf) φ a y).symm
  have hd := dualFormCoefficients_sectionTensor E M e N hf b u
  have hc := canonicalFormCoefficients_smul E M e g b
  rw [show (structureIso E M e).hom.hom.app (op U) g = dualAt u le_rfl a from
    structureIso_eval E M e N a u] at hc
  let B := Partners.evaluation G.data
  let a' : onOpen (FormSheaf.closedFormSheaf E M e G.data 0 0) U :=
    (bundleReading E M e N hf).hom.val.app (op U) a
  let u' : onOpen (FormSheaf.closedFormSheaf E M e (Dual.bundle G.data).data n 0) U :=
    (dualReading E M e N hf).hom.val.app (op U) (sectionTensor b u)
  have hl := congrArg ((canonicalReading E M e).hom.val.app (op U)) (dualEvaluation_sectionTensor a b u)
  have hm := moduleTensorMap_sectionTensor (bundleReading E M e N hf).hom
    (dualReading E M e N hf).hom a (sectionTensor b u)
  have hr := (congrArg ((FormSheaf.contractClosedBilinear E M e B n 0).lift.val.app (op U)) hm).trans
    ((FormSheaf.contractClosedBilinear E M e B n 0).lift_sectionTensor a' u')
  refine hl.trans (Eq.trans ?_ hr.symm)
  refine Subtype.ext ?_
  let C := Tangent.omegaEncoding (ANNSComparison.pure E M e) n (Line.trivial (coordinateAtlas E M e))
  let C' := Tangent.omegaEncoding (ANNSComparison.pure E M e) n (Dual.bundle G.data)
  refine (congrArg (fun z ↦ (FormSheaf.encodeLinear C U z).val) hc).trans (hw.symm.trans ?_)
  exact congrArg (fun z ↦ FormSheaf.wedge B (FormSheaf.encodeLinear G.data.functionEncoding U s).val
    (FormSheaf.encodeLinear C' U z).val (Nat.zero_add 0)) hd.symm

end ComplexGeometry.SerreDuality
