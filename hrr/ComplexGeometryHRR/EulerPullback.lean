module

public import AtiyahSinger.Topology.ComplexCohomologyThomNaturality
public import AtiyahSinger.Topology.EulerRootProduct
public import AtiyahSinger.Topology.ThomNaturality

@[expose] public section

/-!
# Pullback of the Euler class of a complex bundle

The Euler class of a complex bundle is the restriction of the Thom class to the zero section.
A map of total spaces that is a complex isomorphism on each fiber preserves the Thom classes,
hence the Euler classes.
-/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle AtiyahSinger.ComplexBundle.ContinuousHermitianMetric
open Bundle CategoryTheory

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {E : X → Type u} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  {F : Y → Type u} [∀ y, AddCommGroup (F y)] [∀ y, Module ℂ (F y)]
  [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
  (hE : ContinuousHermitianMetric E) (hF : ContinuousHermitianMetric F)
  (r : ℕ) (hrE : ∀ x, Module.finrank ℂ (E x) = r)
  (hrF : ∀ y, Module.finrank ℂ (F y) = r)
  (f : C(X, Y)) (e : ∀ x, E x ≃ₗ[ℂ] F (f x))
  (g : C(TotalSpace Unit E, TotalSpace Unit F))
  (hg : ∀ z, g z = ⟨f z.proj, e z.proj z.snd⟩)

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
include e hg in
/-- The Euler class pulls back along a map that is a complex isomorphism on each fiber. -/
theorem complexCohomologyEulerClass_pullback :
    singularCohomologyPullback ℚ f (2 * r) (hF.complexCohomologyEulerClass r hrF) =
      hE.complexCohomologyEulerClass r hrE := by
  let : ∀ x, NormedAddCommGroup (E x) := hE.fiberNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (E x) := hE.fiberInnerProductSpace
  let : ∀ x, InnerProductSpace ℝ (E x) := hE.realFiberInnerProductSpace
  let : ∀ y, NormedAddCommGroup (F y) := hF.fiberNormedAddCommGroup
  let : ∀ y, InnerProductSpace ℂ (F y) := hF.fiberInnerProductSpace
  let : ∀ y, InnerProductSpace ℝ (F y) := hF.realFiberInnerProductSpace
  let : ∀ x, FiniteDimensional ℂ (E x) := fun x ↦ finite_fiber (E := E) x
  let : ∀ y, FiniteDimensional ℂ (F y) := fun y ↦ finite_fiber (E := F) y
  let V := EuclideanSpace ℝ (Fin (2 * r))
  let := nativeModelTopology E V
  let := hE.realNativeFiberBundle r hrE
  let := hE.realNativeVectorBundle r hrE
  let := nativeModelTopology F V
  let := hF.realNativeFiberBundle r hrF
  let := hF.realNativeVectorBundle r hrF
  let HE := nativeModelTotalHomeomorph E V
  let HF := nativeModelTotalHomeomorph F V
  let G : C(TotalSpace V E, TotalSpace V F) :=
    (⟨HF.symm, HF.symm.continuous⟩ : C(_, _)).comp (g.comp ⟨HE, HE.continuous⟩)
  let eC (x : X) : E x ≃L[ℂ] F (f x) := (e x).toContinuousLinearEquiv
  let eR (x : X) : E x ≃L[ℝ] F (f x) :=
    { (e x).restrictScalars ℝ with
      continuous_toFun := (eC x).continuous
      continuous_invFun := (eC x).symm.continuous }
  have hG (x : X) : G.comp (bundleFiberInclusion (2 * r) E x) =
      (bundleFiberInclusion (2 * r) F (f x)).comp ⟨eR x, (eR x).continuous⟩ :=
    ContinuousMap.ext fun v ↦ congrArg HF.symm (hg ⟨x, v⟩)
  have hN : Set.MapsTo G (bundleNonzero (2 * r) E) (bundleNonzero (2 * r) F) := by
    rintro ⟨x, v⟩ hv
    have hz : G ⟨x, v⟩ = ⟨f x, eR x v⟩ := congrArg (fun t ↦ t v) (hG x)
    change (G ⟨x, v⟩).snd ≠ 0
    rw [hz]
    exact fun hzero ↦ hv ((eR x).injective (hzero.trans (eR x).map_zero.symm))
  let oE := (hE.complexCohomologyOrientation r hrE).rationalization
  let oF := (hF.complexCohomologyOrientation r hrF).rationalization
  have ho (x : X) : relativeSingularCohomologyPullback ℚ
      (⟨eR x, (eR x).continuous⟩ : C(E x, F (f x)))
      (show Set.MapsTo (eR x) {v : E x | v ≠ 0} {v : F (f x) | v ≠ 0} from
        fun _ hv hz ↦ hv ((eR x).injective (hz.trans (eR x).map_zero.symm))) (2 * r)
      (oF.fiberClass (f x)) = oE.fiberClass x :=
    complexCohomologyOrientation_fiberClass_pullback hE hF r hrE hrF x (f x) (eC x)
  have ht := cohomologyThomClass_pullback ℚ (2 * r) E F oE oF f G hN eR hG ho
  change singularCohomologyPullback ℚ f (2 * r) (cohomologyEulerClass ℚ (2 * r) F oF) =
    cohomologyEulerClass ℚ (2 * r) E oE
  unfold cohomologyEulerClass
  rw [← ht]
  have hz : G.comp (bundleZeroSection (2 * r) E) = (bundleZeroSection (2 * r) F).comp f := by
    refine ContinuousMap.ext fun x ↦ ?_
    refine (congrArg (fun t ↦ t 0) (hG x)).trans ?_
    exact congrArg (fun v ↦ (⟨f x, v⟩ : TotalSpace V F)) (eR x).map_zero
  have hsq : singularCohomologyPullback ℚ G (2 * r) ≫
      singularCohomologyPullback ℚ (bundleZeroSection (2 * r) E) (2 * r) =
        singularCohomologyPullback ℚ (bundleZeroSection (2 * r) F) (2 * r) ≫
          singularCohomologyPullback ℚ f (2 * r) := by
    let C := singularCohomologyFunctor ℚ (2 * r)
    change C.map (TopCat.ofHom G).op ≫ C.map (TopCat.ofHom (bundleZeroSection (2 * r) E)).op =
      C.map (TopCat.ofHom (bundleZeroSection (2 * r) F)).op ≫ C.map (TopCat.ofHom f).op
    rw [← C.map_comp, ← C.map_comp, ← op_comp, ← op_comp]
    exact congrArg (fun k : C(_, _) ↦ C.map (TopCat.ofHom k).op) hz
  change _ = (relativeSingularCohomologyPullback ℚ G hN (2 * r) ≫
    relativeSingularCohomologyToOrdinary ℚ (bundleNonzero (2 * r) E) (2 * r) ≫
      singularCohomologyPullback ℚ (bundleZeroSection (2 * r) E) (2 * r))
        (cohomologyThomClass ℚ (2 * r) F oF)
  rw [← Category.assoc, relativeSingularCohomologyPullback_toOrdinary, Category.assoc, hsq]
  rfl

/-- The Euler class pulls back along an isomorphism with the pullback bundle. -/
theorem complexCohomologyEulerClass_eq_pullback_of_iso
    (d : AtiyahSinger.ComplexBundle.Iso E ((f : X → Y) *ᵖ F)) :
    singularCohomologyPullback ℚ f (2 * r) (hF.complexCohomologyEulerClass r hrF) =
      hE.complexCohomologyEulerClass r hrE :=
  complexCohomologyEulerClass_pullback hE hF r hrE hrF f d.linearEquiv
    ((pullbackTotalMap F f).comp ⟨d.totalHomeomorph, d.totalHomeomorph.continuous⟩) fun _ ↦ rfl

end IndexInterop
