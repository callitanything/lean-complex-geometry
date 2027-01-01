module
public import ComplexGeometry.Sheaf.Bundle.Sections
public import ComplexGeometry.LineBundle.Section.OfBundle
public import ComplexGeometry.LineBundle.Bundle
public import ComplexGeometry.LineBundle.Cohomology.Basic
import ComplexGeometry.Sheaf.DirectImage.Local.LocalComparison

/-!
# The section sheaves of line bundles and line cocycles

A holomorphic line bundle and its preferred-trivialization cocycle have
isomorphic module sheaves. A line cocycle and its glued line also have
isomorphic module sheaves. The maps on opens use the preferred frame, and the
induced cohomology maps agree with the corresponding global section maps.
The base and fibers lie in `Type` for sheaves of modules and their cohomology.
The base model can lie in any universe. No compactness or separation is assumed.
-/

open ComplexGeometry Bundle TopologicalSpace CategoryTheory Opposite Function
open scoped Manifold ContDiff Bundle Classical Topology
public noncomputable section

namespace ComplexGeometry.LineCocycle

section SectionValues
variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] (L : LineCocycle E M ι)

/-- The section of the glued line has the stored value in the preferred frame. -/
theorem sectionsEquiv_apply (s : L.sections) (x : M) :
    L.sectionsEquiv s x = s.val x := by rfl

/-- The inverse comparison retains the stored fiber value. -/
theorem sectionsEquiv_symm_apply
    (s : ContMDiffSection 𝓘(ℂ,E) ℂ ∞ L.bundleCore.Fiber) (x : M) :
    (L.sectionsEquiv.symm s).val x = s x := by rfl
end SectionValues

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  (V : M → Type) [TopologicalSpace (TotalSpace ℂ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [FiberBundle ℂ V] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ,E)]

private def extendSection (U : Opens M) (s : ∀ x : U, V x.val) : ∀ x, V x :=
  fun x ↦ if hx : x ∈ U then s ⟨x,hx⟩ else 0

omit [TopologicalSpace (TotalSpace ℂ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, Module ℂ (V x)] [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] in
private theorem extendSection_apply (U : Opens M) (s : ∀ x : U, V x.val) (x : U) :
    extendSection V U s x.val = s x := by simp [extendSection]

omit [∀ x, Module ℂ (V x)] [VectorBundle ℂ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ,E)] in
private theorem section_regularity_at (U : Opens M) (s : ∀ x : U, V x.val) (x : U) :
    ContMDiffAt 𝓘(ℂ,E) (𝓘(ℂ,E).prod 𝓘(ℂ)) ∞
    (fun y : U ↦ TotalSpace.mk' ℂ y.val (s y)) x ↔
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞
      (fun y : U ↦ (trivializationAt ℂ V x.val ⟨y.val, s y⟩).2) x := by
  let t := extendSection V U s
  have h1 := (contMDiffAt_subtype_iff (n := ∞) (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ,E).prod 𝓘(ℂ))
    (U := U) (f := fun y ↦ TotalSpace.mk' ℂ y (t y)) (x := x))
  have h2 := (contMDiffAt_section_iff (E := V) (F := ℂ) (IB := 𝓘(ℂ,E)) (n := ∞) x.val (s := t))
  have h3 := (contMDiffAt_subtype_iff (n := ∞) (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))
    (U := U) (f := fun y ↦ (trivializationAt ℂ V x.val ⟨y, t y⟩).2) (x := x))
  simpa only [show ∀ y : U, t y.val = s y from extendSection_apply V U s] using h1.trans (h2.trans h3.symm)

private theorem coordinate_regularity (U : Opens M) (s : ∀ x : U, V x.val) :
    (fun x : U ↦ bundleCoord V x.val (s x)) ∈ (ofBundle E V).sectionsOn U ↔
      BundleSections.Regular E ℂ V U s := by
  let t := extendSection V U s
  let a : U → ℂ := fun x ↦ bundleCoord V x.val (s x)
  have he (x : U) : (fun y : U ↦ ((ofBundle E V).restrict U).coeff a
      (((ofBundle E V).restrict U).indexAt x) y) =ᶠ[𝓝 x]
      fun y : U ↦ (trivializationAt ℂ V x.val ⟨y.val, s y⟩).2 := by
    filter_upwards [((trivializationAt ℂ V x.val).open_baseSet.preimage continuous_subtypeVal).mem_nhds
      (mem_baseSet_trivializationAt ℂ V x.val)] with y hy
    have hfun : a = (fun z : M ↦ bundleCoord V z (t z)) ∘ Subtype.val := by
      funext z
      dsimp only [a, Function.comp_apply]
      rw [show t z.val = s z from extendSection_apply V U s z]
    rw [hfun]
    change ((ofBundle E V).pullback (contMDiff_subtypeVal (U := U))).coeff _
      ((ofBundle E V).indexAt x.val) y = _
    rw [pullback_coeff_comp]
    change (ofBundle E V).coeff (fun z ↦ bundleCoord V z (t z)) x.val y.val = _
    rw [ofBundle_coeff E V t x.val y.val hy]
    rw [show t y.val = s y from extendSection_apply V U s y]
  have hp := section_regularity_at E V U s
  change a ∈ ((ofBundle E V).restrict U).sections ↔ _
  rw [(ofBundle E V).restrict U |>.mem_sections_iff_at_index]
  constructor
  · intro hs x
    apply (hp x).mpr
    exact (hs x).congr_of_eventuallyEq (he x).symm
  · intro hs x
    apply ((hp x).mp (hs x)).congr_of_eventuallyEq
    exact he x

/-- The two descriptions of sections agree on every open set. -/
def ofBundleSectionsOnEquiv (U : Opens M) :
    BundleSections.sectionsOn E ℂ V U ≃ₗ[HolomorphicFunction E U] (ofBundle E V).sectionsOn U where
  toFun s := ⟨fun x ↦ bundleCoord V x.val (s.val x),
    (coordinate_regularity E V U s.val).mpr ((BundleSections.mem_sectionsOn_iff E ℂ V U s.val).mp s.property)⟩
  invFun t := ⟨fun x ↦ (bundleCoord V x.val).symm (t.val x), by
    apply (BundleSections.mem_sectionsOn_iff E ℂ V U _).mpr
    apply (coordinate_regularity E V U _).mp
    have he : (fun x : U ↦ bundleCoord V x.val ((bundleCoord V x.val).symm (t.val x))) = t.val := by
      funext x
      exact (bundleCoord V x.val).apply_symm_apply _
    rw [he]
    exact t.property⟩
  left_inv := by
    intro s
    apply Subtype.ext
    funext x
    exact (bundleCoord V x.val).symm_apply_apply _
  right_inv := by
    intro t
    apply Subtype.ext
    funext x
    exact (bundleCoord V x.val).apply_symm_apply _
  map_add' := by
    intro s t
    apply Subtype.ext
    funext x
    exact map_add (bundleCoord V x.val) _ _
  map_smul' := by
    intro g s
    apply Subtype.ext
    funext x
    change bundleCoord V x.val (g x • s.val x) = g x • bundleCoord V x.val (s.val x)
    exact map_smul (bundleCoord V x.val) (g x) (s.val x)

/-- The section comparison reads each value in the preferred frame. -/
theorem ofBundleSectionsOnEquiv_apply (U : Opens M)
    (s : BundleSections.sectionsOn E ℂ V U) (x : U) :
    (ofBundleSectionsOnEquiv E V U s).val x = bundleCoord V x.val (s.val x) := by rfl

/-- The inverse comparison recovers the vector from its preferred coordinate. -/
theorem ofBundleSectionsOnEquiv_symm_apply (U : Opens M)
    (s : (ofBundle E V).sectionsOn U) (x : U) :
    ((ofBundleSectionsOnEquiv E V U).symm s).val x =
      (bundleCoord V x.val).symm (s.val x) := by rfl

/-- Comparison of the two module sheaves on an open set. -/
def ofBundleOnOpenEquiv (U : Opens M) :
    HolomorphicModule.onOpen (BundleSections.moduleSheaf E ℂ V) U ≃ₗ[HolomorphicFunction E U]
      HolomorphicModule.onOpen (ofBundle E V).moduleSheaf U :=
  (BundleSections.onOpenEquiv E ℂ V U).trans (ofBundleSectionsOnEquiv E V U)

private theorem ofBundleOnOpenEquiv_natural {U W : Opens M} (h : U ≤ W)
    (s : HolomorphicModule.onOpen (BundleSections.moduleSheaf E ℂ V) W) :
    HolomorphicModule.restrict (ofBundle E V).moduleSheaf h (ofBundleOnOpenEquiv E V W s) =
      ofBundleOnOpenEquiv E V U (HolomorphicModule.restrict (BundleSections.moduleSheaf E ℂ V) h s) := by
  apply Subtype.ext
  funext x
  change bundleCoord V x.val ((BundleSections.onOpenEquiv E ℂ V W s).val ⟨x.val, h x.property⟩) =
    bundleCoord V x.val ((BundleSections.onOpenEquiv E ℂ V U
      (HolomorphicModule.restrict (BundleSections.moduleSheaf E ℂ V) h s)).val x)
  rw [BundleSections.onOpenEquiv_restrict]

/-- The sheaf of sections of a holomorphic line bundle agrees with its cocycle sheaf. -/
def ofBundleModuleIso : BundleSections.moduleSheaf E ℂ V ≅ (ofBundle E V).moduleSheaf :=
  HolomorphicModule.isoOfBasis (fun U ↦ (ofBundleOnOpenEquiv E V U).toLinearMap)
    (fun {_ _} h s ↦ ofBundleOnOpenEquiv_natural E V h s)
    (fun U _x hx ↦ ⟨U, hx, le_rfl, (ofBundleOnOpenEquiv E V U).bijective⟩)

/-- The sheaf isomorphism reads the section in the preferred frame at each point. -/
theorem ofBundleModuleIso_hom_apply (U : Opens M)
    (s : HolomorphicModule.onOpen (BundleSections.moduleSheaf E ℂ V) U) (x : U) :
    ((ofBundleModuleIso E V).hom.val.app (op U) s : (ofBundle E V).sectionsOn U).val x =
      bundleCoord V x.val ((BundleSections.onOpenEquiv E ℂ V U s).val x) := by
  change (show (ofBundle E V).sectionsOn U from
    (ofBundleModuleIso E V).hom.val.app (op U) s).val x = _
  unfold ofBundleModuleIso
  rw [HolomorphicModule.isoOfBasis_hom_apply]
  rfl

/-- The sheaf isomorphism acts by the comparison on each open set. -/
theorem ofBundleModuleIso_hom_app (U : Opens M)
    (s : HolomorphicModule.onOpen (BundleSections.moduleSheaf E ℂ V) U) :
    (ofBundleModuleIso E V).hom.val.app (op U) s = ofBundleOnOpenEquiv E V U s := by
  apply Subtype.ext
  funext x
  exact ofBundleModuleIso_hom_apply E V U s x

/-- The cohomology comparison induced by the sheaf isomorphism. -/
@[expose] def ofBundleCohomologyEquiv (q : ℕ) : moduleCohomology (BundleSections.moduleSheaf E ℂ V) q ≃ₗ[ℂ]
    (ofBundle E V).cohomology q := moduleCohomologyEquiv q (ofBundleModuleIso E V)

private theorem cohomologyZero_iso_apply {ι : Type*} (L : LineCocycle E M ι)
    (N : SheafOfModules.{0} (holomorphicStructureSheaf E M)) (φ : N ≅ L.moduleSheaf)
    (x : moduleCohomology N 0) (p : M) :
    (L.cohomologyZero (moduleCohomologyEquiv 0 φ x)).val p =
      (show L.sectionsOn ⊤ from φ.hom.val.app (op ⊤) (moduleCohomologyZero N x)).val ⟨p, by simp⟩ := by
  have hv := L.sectionsTopEquiv_apply
    (L.sectionsTopEquiv.symm (moduleCohomologyZero L.moduleSheaf
      (moduleCohomologyEquiv 0 φ x))) ⟨p, by simp⟩
  erw [LinearEquiv.apply_symm_apply] at hv
  change (L.sectionsTopEquiv.symm (moduleCohomologyZero L.moduleSheaf
      (moduleCohomologyEquiv 0 φ x))).val p = _
  rw [← hv]
  change (show L.sectionsOn ⊤ from moduleCohomologyZero L.moduleSheaf
    (moduleCohomologyMap 0 φ.hom x)).val ⟨p, by simp⟩ = _
  rw [moduleCohomologyZero_naturality]

/-- The degree-zero comparison reads a global section in the preferred frame. -/
theorem ofBundleCohomologyEquiv_zero_apply
    (x : moduleCohomology (BundleSections.moduleSheaf E ℂ V) 0) (p : M) :
    ((ofBundle E V).cohomologyZero (ofBundleCohomologyEquiv E V 0 x)).val p =
      bundleCoord V p (BundleSections.cohomologyZero E ℂ V x p) := by
  have h := cohomologyZero_iso_apply E (ofBundle E V)
    (BundleSections.moduleSheaf E ℂ V) (ofBundleModuleIso E V) x p
  have ha := ofBundleModuleIso_hom_apply E V ⊤
    (moduleCohomologyZero (BundleSections.moduleSheaf E ℂ V) x) ⟨p, by simp⟩
  rw [← BundleSections.cohomologyZero_apply] at ha
  exact h.trans ha

section FromCocycle
variable {E} {ι : Type*} (L : LineCocycle E M ι)

private theorem cocycle_regularity (U : Opens M) (s : ∀ x : U, L.bundleCore.Fiber x.val) :
    (fun x : U ↦ s x) ∈ L.sectionsOn U ↔
      BundleSections.Regular E ℂ L.bundleCore.Fiber U s := by
  let t := extendSection L.bundleCore.Fiber U s
  let tc : M → ℂ := fun x ↦ t x
  let a : U → ℂ := fun x ↦ s x
  have he (x : U) : (fun y : U ↦ (L.restrict U).coeff a
      ((L.restrict U).indexAt x) y) =ᶠ[𝓝 x]
      fun y : U ↦ (trivializationAt ℂ L.bundleCore.Fiber x.val ⟨y.val, s y⟩).2 := by
    filter_upwards [((trivializationAt ℂ L.bundleCore.Fiber x.val).open_baseSet.preimage
      continuous_subtypeVal).mem_nhds (mem_baseSet_trivializationAt ℂ L.bundleCore.Fiber x.val)] with y hy
    have ht : a = tc ∘ Subtype.val := by
      funext z
      exact (extendSection_apply L.bundleCore.Fiber U s z).symm
    rw [ht]
    change (L.pullback (contMDiff_subtypeVal (U := U))).coeff _ (L.indexAt x.val) y = _
    rw [pullback_coeff_comp]
    change L.factor (L.indexAt y.val) (L.indexAt x.val) y.val * tc y.val = _
    rw [show tc y.val = s y from extendSection_apply L.bundleCore.Fiber U s y]
    rfl
  have hp := section_regularity_at E L.bundleCore.Fiber U s
  change a ∈ (L.restrict U).sections ↔ _
  rw [(L.restrict U).mem_sections_iff_at_index]
  constructor
  · intro hs x
    exact (hp x).mpr ((hs x).congr_of_eventuallyEq (he x).symm)
  · intro hs x
    exact ((hp x).mp (hs x)).congr_of_eventuallyEq (he x)

/-- Sections of the glued line agree with the original cocycle sections. -/
def cocycleSectionsOnEquiv (U : Opens M) :
    BundleSections.sectionsOn E ℂ L.bundleCore.Fiber U ≃ₗ[HolomorphicFunction E U] L.sectionsOn U where
  toFun s := ⟨fun x ↦ s.val x, (cocycle_regularity L U s.val).mpr
    ((BundleSections.mem_sectionsOn_iff E ℂ L.bundleCore.Fiber U s.val).mp s.property)⟩
  invFun s := ⟨fun x ↦ s.val x, (BundleSections.mem_sectionsOn_iff E ℂ L.bundleCore.Fiber U _).mpr
    ((cocycle_regularity L U _).mp s.property)⟩
  left_inv := by intro s; apply Subtype.ext; rfl
  right_inv := by intro s; apply Subtype.ext; rfl
  map_add' := by intro s t; apply Subtype.ext; rfl
  map_smul' := by intro a s; apply Subtype.ext; rfl

/-- The section comparison retains the stored fiber coordinate. -/
theorem cocycleSectionsOnEquiv_apply (U : Opens M)
    (s : BundleSections.sectionsOn E ℂ L.bundleCore.Fiber U) (x : U) :
    (L.cocycleSectionsOnEquiv U s).val x = s.val x := by rfl

/-- The inverse comparison retains the stored fiber coordinate. -/
theorem cocycleSectionsOnEquiv_symm_apply (U : Opens M) (s : L.sectionsOn U) (x : U) :
    ((L.cocycleSectionsOnEquiv U).symm s).val x = s.val x := by rfl

/-- The comparison of sections on an open set. -/
def cocycleOnOpenEquiv (U : Opens M) :
    HolomorphicModule.onOpen (BundleSections.moduleSheaf E ℂ L.bundleCore.Fiber) U ≃ₗ[HolomorphicFunction E U]
      HolomorphicModule.onOpen L.moduleSheaf U :=
  (BundleSections.onOpenEquiv E ℂ L.bundleCore.Fiber U).trans (cocycleSectionsOnEquiv L U)

private theorem cocycleOnOpenEquiv_natural {U W : Opens M} (h : U ≤ W)
    (s : HolomorphicModule.onOpen (BundleSections.moduleSheaf E ℂ L.bundleCore.Fiber) W) :
    HolomorphicModule.restrict L.moduleSheaf h (cocycleOnOpenEquiv L W s) =
      cocycleOnOpenEquiv L U
        (HolomorphicModule.restrict (BundleSections.moduleSheaf E ℂ L.bundleCore.Fiber) h s) := by
  apply Subtype.ext
  funext x
  change (BundleSections.onOpenEquiv E ℂ L.bundleCore.Fiber W s).val ⟨x.val, h x.property⟩ =
    (BundleSections.onOpenEquiv E ℂ L.bundleCore.Fiber U
      (HolomorphicModule.restrict (BundleSections.moduleSheaf E ℂ L.bundleCore.Fiber) h s)).val x
  rw [BundleSections.onOpenEquiv_restrict]

/-- The module sheaf of the glued line is the cocycle module sheaf. -/
def cocycleModuleIso : BundleSections.moduleSheaf E ℂ L.bundleCore.Fiber ≅ L.moduleSheaf :=
  HolomorphicModule.isoOfBasis (fun U ↦ (cocycleOnOpenEquiv L U).toLinearMap)
    (fun {_ _} h s ↦ cocycleOnOpenEquiv_natural L h s)
    (fun U _x hx ↦ ⟨U, hx, le_rfl, (cocycleOnOpenEquiv L U).bijective⟩)

/-- The sheaf comparison uses the stored fiber coordinate. -/
theorem cocycleModuleIso_hom_apply (U : Opens M)
    (s : HolomorphicModule.onOpen (BundleSections.moduleSheaf E ℂ L.bundleCore.Fiber) U) (x : U) :
    ((cocycleModuleIso L).hom.val.app (op U) s : L.sectionsOn U).val x =
      (BundleSections.onOpenEquiv E ℂ L.bundleCore.Fiber U s).val x := by
  change (show L.sectionsOn U from (cocycleModuleIso L).hom.val.app (op U) s).val x = _
  unfold cocycleModuleIso
  rw [HolomorphicModule.isoOfBasis_hom_apply]
  rfl

/-- The sheaf isomorphism acts by the comparison on each open set. -/
theorem cocycleModuleIso_hom_app (U : Opens M)
    (s : HolomorphicModule.onOpen (BundleSections.moduleSheaf E ℂ L.bundleCore.Fiber) U) :
    L.cocycleModuleIso.hom.val.app (op U) s = L.cocycleOnOpenEquiv U s := by
  apply Subtype.ext
  funext x
  exact L.cocycleModuleIso_hom_apply U s x

/-- The comparison of the cohomology groups of the glued line. -/
@[expose] def cocycleCohomologyEquiv (q : ℕ) :
    moduleCohomology (BundleSections.moduleSheaf E ℂ L.bundleCore.Fiber) q ≃ₗ[ℂ]
      L.cohomology q := moduleCohomologyEquiv q (cocycleModuleIso L)


/-- The degree-zero comparison is compatible with the global-section comparison. -/
theorem cocycleCohomologyEquiv_zero_apply
    (x : moduleCohomology (BundleSections.moduleSheaf E ℂ L.bundleCore.Fiber) 0) (p : M) :
    (L.cohomologyZero (cocycleCohomologyEquiv L 0 x)).val p =
      BundleSections.cohomologyZero E ℂ L.bundleCore.Fiber x p := by
  have h := cohomologyZero_iso_apply E L
    (BundleSections.moduleSheaf E ℂ L.bundleCore.Fiber) L.cocycleModuleIso x p
  have ha := L.cocycleModuleIso_hom_apply ⊤
    (moduleCohomologyZero (BundleSections.moduleSheaf E ℂ L.bundleCore.Fiber) x) ⟨p, by simp⟩
  rw [← BundleSections.cohomologyZero_apply] at ha
  exact h.trans ha

end FromCocycle

end ComplexGeometry.LineCocycle
