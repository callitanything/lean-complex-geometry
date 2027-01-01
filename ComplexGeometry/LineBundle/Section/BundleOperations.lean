module
public import ComplexGeometry.LineBundle.Section.BundleComparison
public import ComplexGeometry.LineBundle.Section.BundleFiberOperations
public import ComplexGeometry.LineBundle.Tensor.ModuleTensor
public import ComplexGeometry.Sheaf.Module.Tensor.Maps
public import ComplexGeometry.Sheaf.Module.Hom.Maps
public import ComplexGeometry.LineBundle.Morphism.ModuleHom
public import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso

/-!
# Tensor products and duals of section sheaves of holomorphic lines

For a holomorphic complex line bundle, the section-sheaf comparison identifies
its tensor product with the cocycle tensor and its sheaf dual with the cocycle
hom to the trivial line. The formulas below evaluate products and duals on
opens in the preferred frames. The model may lie in any universe. The base and
fibers lie in `Type` for sheaves of modules. No compactness or separation is
assumed. The fiberwise tensor equivalence is a separate construction.
-/

open ComplexGeometry Bundle TopologicalSpace CategoryTheory Opposite
open scoped Manifold ContDiff Bundle TensorProduct
open HolomorphicModule
public noncomputable section

namespace ComplexGeometry.LineCocycle

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  (V W : M → Type)
  [TopologicalSpace (TotalSpace ℂ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ,E)]
  [TopologicalSpace (TotalSpace ℂ W)] [∀ x, TopologicalSpace (W x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)] [FiberBundle ℂ W] [VectorBundle ℂ ℂ W]
  [ContMDiffVectorBundle ∞ ℂ W 𝓘(ℂ,E)]

/-- Compare the tensor product of section sheaves with the cocycle tensor. -/
@[expose] def bundleTensorModuleIso :
    moduleTensor (BundleSections.moduleSheaf E ℂ V) (BundleSections.moduleSheaf E ℂ W) ≅
      ((ofBundle E V).tensor (ofBundle E W)).moduleSheaf :=
  moduleTensorIso (ofBundleModuleIso E V) (ofBundleModuleIso E W) ≪≫
    (ofBundle E V).tensorModuleIso (ofBundle E W)

/-- A pure tensor maps to the product of the two preferred coordinates. -/
theorem bundleTensorModuleIso_apply (U : Opens M)
    (s : onOpen (BundleSections.moduleSheaf E ℂ V) U)
    (t : onOpen (BundleSections.moduleSheaf E ℂ W) U) (x : U) :
    (((bundleTensorModuleIso E V W).hom.val.app (op U) (sectionTensor s t)) :
      ((ofBundle E V).tensor (ofBundle E W)).sectionsOn U).val x =
        bundleCoord V x.val ((BundleSections.onOpenEquiv E ℂ V U s).val x) *
          bundleCoord W x.val ((BundleSections.onOpenEquiv E ℂ W U t).val x) := by
  change (show ((ofBundle E V).tensor (ofBundle E W)).sectionsOn U from
    (bundleTensorModuleIso E V W).hom.val.app (op U) (sectionTensor s t)).val x = _
  unfold bundleTensorModuleIso
  rw [CategoryTheory.Iso.trans_hom]
  change (show ((ofBundle E V).tensor (ofBundle E W)).sectionsOn U from
    ((ofBundle E V).tensorModuleIso (ofBundle E W)).hom.val.app (op U)
      ((moduleTensorMap (ofBundleModuleIso E V).hom (ofBundleModuleIso E W).hom).val.app (op U)
        (sectionTensor s t))).val x = _
  rw [moduleTensorMap_sectionTensor]
  let a : (ofBundle E V).sectionsOn U := (ofBundleModuleIso E V).hom.val.app (op U) s
  let b : (ofBundle E W).sectionsOn U := (ofBundleModuleIso E W).hom.val.app (op U) t
  have h := (ofBundle E V).tensorModuleIso_sectionTensor (ofBundle E W) a b
  have hx := congrArg (fun v : ((ofBundle E V).tensor (ofBundle E W)).sectionsOn U ↦ v.val x) h
  have ha := ofBundleModuleIso_hom_apply E V U s x
  have hb := ofBundleModuleIso_hom_apply E W U t x
  change a.val x = _ at ha
  change b.val x = _ at hb
  change (show ((ofBundle E V).tensor (ofBundle E W)).sectionsOn U from
    ((ofBundle E V).tensorModuleIso (ofBundle E W)).hom.val.app (op U) (sectionTensor a b)).val x = _
  rw [hx, sectionProduct_apply, ha, hb]


/-- Evaluation of a pure tensor agrees with the fiberwise tensor comparison. -/
theorem bundleTensorModuleIso_apply_fiber (U : Opens M)
    (s : onOpen (BundleSections.moduleSheaf E ℂ V) U)
    (t : onOpen (BundleSections.moduleSheaf E ℂ W) U) (x : U) :
    (((bundleTensorModuleIso E V W).hom.val.app (op U) (sectionTensor s t)) :
      ((ofBundle E V).tensor (ofBundle E W)).sectionsOn U).val x =
        bundleTensorFiberEquiv E V W x.val
          (((BundleSections.onOpenEquiv E ℂ V U s).val x) ⊗ₜ[ℂ]
            ((BundleSections.onOpenEquiv E ℂ W U t).val x)) := by
  rw [bundleTensorModuleIso_apply, bundleTensorFiberEquiv_tmul]

/-- Compare the dual section sheaf with the cocycle hom into the trivial line. -/
@[expose] def bundleDualModuleIso : moduleDual (BundleSections.moduleSheaf E ℂ V) ≅
    ((ofBundle E V).homLine (trivial E M)).moduleSheaf :=
  moduleHomIso (ofBundleModuleIso E V) (trivialModuleIso E M).symm ≪≫
    ((ofBundle E V).homModuleIso (trivial E M)).symm

/-- The coefficient of a dual section evaluates a section on any smaller open. -/
theorem bundleDualModuleIso_apply (U : Opens M)
    (P : Opens M) (h : P ≤ U)
    (a : onOpen (BundleSections.moduleSheaf E ℂ V) P)
    (u : onOpen (moduleDual (BundleSections.moduleSheaf E ℂ V)) U) (x : P) :
    (((bundleDualModuleIso E V).hom.val.app (op U) u) :
      ((ofBundle E V).homLine (trivial E M)).sectionsOn U).val (Opens.inclusion h x) *
      bundleCoord V x.val ((BundleSections.onOpenEquiv E ℂ V P a).val x) = dualAt u h a x := by
  let L := ofBundle E V
  let T := trivial E M
  let F := ofBundleModuleIso E V
  let G := trivialModuleIso E M
  let d : (L.homLine T).sectionsOn U := (bundleDualModuleIso E V).hom.val.app (op U) u
  let b : L.sectionsOn P := F.hom.val.app (op P) a
  have hb : b.val x = bundleCoord V x.val ((BundleSections.onOpenEquiv E ℂ V P a).val x) :=
    ofBundleModuleIso_hom_apply E V P a x
  have hd : (L.homModuleIso T).hom.val.app (op U) d =
      (moduleHomIso F G.symm).hom.val.app (op U) u := by
    dsimp only [d, bundleDualModuleIso]
    have h := congrArg (fun k ↦ k.val.app (op U) ((moduleHomIso F G.symm).hom.val.app (op U) u))
      (L.homModuleIso T).inv_hom_id
    exact h
  have hd' : L.homLineToModuleHom T U d =
      (moduleHomIso F G.symm).hom.val.app (op U) u := by
    rw [← L.homModuleIso_hom_app]
    exact hd
  have he := congrArg (fun v : onOpen (moduleHom L.moduleSheaf T.moduleSheaf) U ↦
    ((homAt v h b) : T.sectionsOn P).val x) hd'
  have hl := L.homAt_homLineToModuleHom T d h b
  have hv := congrArg (fun v : T.sectionsOn P ↦ v.val x) hl
  have hm := L.multiplyOn_apply T d h b x
  have hF : F.inv.val.app (op P) b = a := by
    dsimp only [b]
    have h := congrArg (fun k ↦ k.val.app (op P) a) F.hom_inv_id
    exact h
  have hG : ((G.inv.val.app (op P) (dualAt u h a)) : T.sectionsOn P).val x =
      dualAt u h a x := trivialModuleIso_inv_apply E M _ x
  rw [← hb]
  change d.val (Opens.inclusion h x) * b.val x = dualAt u h a x
  refine hm.symm.trans (hv.symm.trans (he.trans ?_))
  change ((G.inv.val.app (op P) (homAt u h (F.inv.val.app (op P) b))) : T.sectionsOn P).val x = _
  rw [hF]
  exact hG

/-- The dual section acts through the comparison of the dual fiber. -/
theorem bundleDualModuleIso_apply_fiber (U P : Opens M) (h : P ≤ U)
    (a : onOpen (BundleSections.moduleSheaf E ℂ V) P)
    (u : onOpen (moduleDual (BundleSections.moduleSheaf E ℂ V)) U) (x : P) :
    (bundleDualFiberEquiv E V x.val).symm
        (((bundleDualModuleIso E V).hom.val.app (op U) u :
          ((ofBundle E V).homLine (trivial E M)).sectionsOn U).val (Opens.inclusion h x))
      ((BundleSections.onOpenEquiv E ℂ V P a).val x) = dualAt u h a x := by
  rw [bundleDualFiberEquiv_evaluate E V x.val]
  erw [LinearEquiv.apply_symm_apply]
  change @HMul.hMul ℂ ℂ ℂ inferInstance
    (bundleCoord V x.val ((BundleSections.onOpenEquiv E ℂ V P a).val x))
    (((bundleDualModuleIso E V).hom.val.app (op U) u :
      ((ofBundle E V).homLine (trivial E M)).sectionsOn U).val (Opens.inclusion h x)) = _
  rw [mul_comm]
  exact bundleDualModuleIso_apply E V U P h a u x

end ComplexGeometry.LineCocycle
