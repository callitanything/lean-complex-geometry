module

public import AtiyahSinger.Topology.EulerRootProduct
public import ComplexGeometryHRR.OrientationSign
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

/-!
# The Euler classes of the index library and of TauCeti

Both libraries define the Euler class of a complex bundle by a Thom class that is normalized on
each fiber. The two normalizations differ by the sign between the generators of local homology,
so the Euler classes differ by the same sign.
-/

noncomputable section
namespace IndexInterop

open CategoryTheory AtiyahSinger TauCeti Module

/-- Both libraries orient a complex vector space by `v₁, iv₁, …, vᵣ, ivᵣ`. -/
theorem complexBasisRealification_orientation {V : Type} [AddCommGroup V]
    [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] {r : ℕ}
    (b : Basis (Fin r) ℂ V) (h : r = finrank ℂ V) :
    (complexBasisRealification b).orientation =
      Orientation.reindex ℝ V (finCongr (by rw [h])) (complexOrientation V) := by
  rw [← b.complexOrientation_eq_reindex h, ← Basis.orientation_reindex]
  congr 1
  refine Basis.eq_of_apply_eq fun j ↦ ?_
  obtain ⟨⟨i, k⟩, rfl⟩ := (complexRealIndexEquiv r).surjective j
  have hj : complexRealIndexEquiv r (i, k) =
      finProdFinEquiv.trans (finCongr (Nat.mul_comm r 2)) (i, k) := by
    ext
    simp [finProdFinEquiv, add_comm]
  rw [Basis.reindex_apply, Equiv.symm_apply_apply, hj, complexBasisRealification,
    Basis.reindex_apply, Equiv.symm_apply_apply, Basis.complexToReal_apply,
    Basis.smulTower'_apply]

section EulerComparison

open Bundle AtiyahSinger.ComplexBundle

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  (h : ContinuousHermitianMetric E) {r : ℕ} (hr : ∀ x, finrank ℂ (E x) = r + 1)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F] {G : X → Type} [TopologicalSpace (TotalSpace F G)]
  [∀ x, AddCommGroup (G x)] [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)]
  [∀ x, IsScalarTower ℝ ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle F G]
  [VectorBundle ℂ F G] (hF : finrank ℂ F = r + 1)
  (e : ∀ x, E x ≃ₗ[ℂ] G x) (g : C(TotalSpace Unit E, TotalSpace F G))
  (hg : ∀ z, g z = ⟨z.proj, e z.proj z.snd⟩)

local instance realVectorBundle : VectorBundle ℝ F G := VectorBundle.restrictScalars ℝ ℂ F G

include e hg in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- Let `g : E → G` be continuous and a complex isomorphism on each fiber, of rank `r + 1`. The
rational Euler class of `G` in TauCeti is the common sign times the Euler class of `E` in the
index library. -/
theorem rationalization_complexEulerClass :
    singularCohomologyRationalization X (2 * r + 2)
      ((integerAbs Linear.preadditiveIntLinear X (2 * r + 2)).hom (complexEulerClass F G hF)) =
      orientationSign (2 * r + 1) • h.complexCohomologyEulerClass (r + 1) hr := by
  let : ∀ x, NormedAddCommGroup (E x) := h.fiberNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (E x) := h.fiberInnerProductSpace
  let : ∀ x, InnerProductSpace ℝ (E x) := h.realFiberInnerProductSpace
  let V := EuclideanSpace ℝ (Fin (2 * (r + 1)))
  let := nativeModelTopology E V
  let := h.realNativeFiberBundle (r + 1) hr
  let := h.realNativeVectorBundle (r + 1) hr
  have hfin (x : X) : FiniteDimensional ℂ (E x) := finite_fiber (E := E) x
  let H := nativeModelTotalHomeomorph E V
  let f : C(TotalSpace V E, TotalSpace F G) := g.comp ⟨H, H.continuous⟩
  have hf (z : TotalSpace V E) : f z = ⟨z.proj, e z.proj z.snd⟩ := hg (H z)
  have hN : Set.MapsTo f (bundleNonzero (2 * (r + 1)) E) (zeroSectionCompl F G) := by
    intro z hz
    apply mem_zeroSectionCompl.mpr
    rw [hf]
    exact fun h0 ↦ hz ((e z.proj).map_eq_zero_iff.mp h0)
  let L := Linear.preadditiveIntLinear (C := ModuleCat.{0} ℤ)
  let O := VectorBundleOrientation.reindex
    (finCongr (show 2 * finrank ℂ F = 2 * r + 1 + 1 by omega))
    (VectorBundleOrientation.complex F G)
  have hF' : finrank ℝ F = 2 * r + 1 + 1 := by
    rw [finrank_real_eq_two_mul_finrank_complex, hF]; ring
  let u := (integerIso L (bundleNonzero (2 * (r + 1)) E) (2 * r + 2)).hom
    (TopPair.singularCohomologyMap (subsetMap f hN) (2 * r + 2) (O.thomClass hF'))
  let o := h.complexCohomologyOrientation (r + 1) hr
  have hfiber (x : X) : relativeSingularCohomologyPullback ℤ
      (bundleFiberInclusion (2 * (r + 1)) E x) (A := {v : E x | v ≠ 0})
        (B := bundleNonzero (2 * (r + 1)) E) (fun _ hv ↦ hv) (2 * (r + 1)) u =
          orientationSign (2 * r + 1) • o.fiberClass x := by
    let b : Basis (Fin (r + 1)) ℂ (E x) := finBasisOfFinrankEq ℂ (E x) (hr x)
    let ω := h.complexRealOrientation (r + 1) hr x
    have hE : finrank ℝ (E x) = 2 * r + 1 + 1 := by
      rw [finrank_real_eq_two_mul_finrank_complex, hr x]; ring
    let c := trivializationAt F G x
    have hx : x ∈ c.baseSet := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := G) x
    let d₀ : E x ≃ₗ[ℂ] F := (e x).trans (c.linearEquivAt ℂ x hx)
    let d : E x ≃L[ℝ] F := (d₀.restrictScalars ℝ).toContinuousLinearEquiv
    have hω : Orientation.map _ d.toLinearEquiv ω = c.mapOrientation _ hx (O x) := by
      have ho : ω = Orientation.reindex ℝ (E x) (finCongr (by rw [hr x]))
          (complexOrientation (E x)) :=
        (h.complexRealOrientation_basis (r + 1) hr x b).symm.trans
          (complexBasisRealification_orientation b (hr x).symm)
      rw [ho, Orientation.map_reindex]
      refine Eq.trans ?_ (VectorBundleOrientation.mapOrientation_reindex_complex F G _ c hx).symm
      refine (congrArg _ (LinearEquiv.map_complexOrientation d₀)).trans ?_
      exact Orientation.reindex_finCongr_reindex_finCongr ..
    let c' := c.continuousLinearEquivAt ℝ x hx
    let e' : E x ≃L[ℝ] G x := d.trans c'.symm
    have hpair : subsetMap (bundleFiberInclusion (2 * (r + 1)) E x)
        (show Set.MapsTo _ {v : E x | v ≠ 0} (bundleNonzero (2 * (r + 1)) E) from fun _ hv ↦ hv) ≫
          subsetMap f hN = e'.complZeroPairIso.hom ≫ fiberThomPairMap F G x := by
      refine TopPair.hom_ext_of_fst _ (TopCat.ext fun (v : E x) ↦ ?_)
      simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, subsetMap,
        TopPair.ofSubsetMap_fst_apply, fiberThomPairMap_fst_apply]
      refine (hf ⟨x, v⟩).trans (congrArg (fun w ↦ (⟨x, w⟩ : TotalSpace F G)) ?_)
      refine Eq.trans ?_ (e'.complZeroPairIso_hom_fst_apply v).symm
      refine c'.injective (Eq.trans ?_ (c'.apply_symm_apply (d v)).symm)
      rfl
    have hcomp : e'.complZeroPairIso.hom ≫ c'.complZeroPairIso.hom = d.complZeroPairIso.hom := by
      refine TopPair.hom_ext_of_fst _ (TopCat.ext fun (v : E x) ↦ ?_)
      simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
        ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply]
      exact c'.apply_symm_apply (d v)
    have hclass : TopPair.singularCohomologyMap (subsetMap (bundleFiberInclusion (2 * (r + 1)) E x)
        (show Set.MapsTo _ {v : E x | v ≠ 0} (bundleNonzero (2 * (r + 1)) E) from fun _ hv ↦ hv))
          (2 * r + 2) (TopPair.singularCohomologyMap (subsetMap f hN) (2 * r + 2)
            (O.thomClass hF')) = ω.localCohomologyClass hE := by
      rw [← TopPair.singularCohomologyMap_comp_apply, hpair,
        TopPair.singularCohomologyMap_comp_apply,
        O.singularCohomologyMap_fiberThomPairMap_thomClass hF' c hx,
        ← TopPair.singularCohomologyMap_comp_apply]
      refine (congrArg (fun k ↦ TopPair.singularCohomologyMap k (2 * r + 2) _) hcomp).trans ?_
      rw [← hω]
      exact Orientation.singularCohomologyMap_localCohomologyClass d ω hE hF'
    refine Eq.trans ?_ ((realOrientationClass_eq_sign (complexBasisRealification b) ω hE).trans
      (congrArg (orientationSign (2 * r + 1) • ·) ?_))
    · refine (ConcreteCategory.congr_hom (integer_natural L (bundleFiberInclusion
        (2 * (r + 1)) E x) (show Set.MapsTo _ {v : E x | v ≠ 0} (bundleNonzero (2 * (r + 1)) E)
          from fun _ hv ↦ hv) (2 * r + 2)) (TopPair.singularCohomologyMap (subsetMap f hN)
            (2 * r + 2) (O.thomClass hF'))).trans ?_
      exact congrArg (integerIso L {v : E x | v ≠ 0} (2 * r + 2)).hom hclass
    · exact (geometricCohomologyOrientation_fiberClass (2 * (r + 1)) E
        (h.complexRealOrientation (r + 1) hr)
        (h.complexRealOrientation_locally_compatible (r + 1) hr) x
        (complexBasisRealification b)).symm
  have hu : u = orientationSign (2 * r + 1) • cohomologyThomClass ℤ (2 * (r + 1)) E o := by
    have hs : orientationSign (2 * r + 1) • u = cohomologyThomClass ℤ (2 * (r + 1)) E o := by
      refine (existsUnique_cohomologyThomClass ℤ (2 * (r + 1)) E o).unique (fun x ↦ ?_)
        (existsUnique_cohomologyThomClass ℤ (2 * (r + 1)) E o).exists.choose_spec
      refine (map_zsmul _ _ _).trans ((congrArg (orientationSign (2 * r + 1) • ·)
        (hfiber x)).trans ?_)
      rw [← mul_smul, ← pow_two, orientationSign_sq, one_smul]
    rw [← hs, ← mul_smul, ← pow_two, orientationSign_sq, one_smul]
  have hz : TopCat.ofHom (bundleZeroSection (2 * (r + 1)) E) ≫ TopPair.Hom.fst (subsetMap f hN) =
      zeroSectionHom F G := by
    refine TopCat.ext fun (x : X) ↦ ?_
    rw [ConcreteCategory.comp_apply, zeroSectionHom_apply]
    refine (TopPair.ofSubsetMap_fst_apply (TopCat.ofHom f) hN _).trans ?_
    exact (hf ⟨x, 0⟩).trans (congrArg (fun w ↦ (⟨x, w⟩ : TotalSpace F G)) (e x).map_zero)
  have hreturn : TopPair.singularCohomologyMap (subsetMap f hN) (2 * r + 2) ≫
      (integerIso L (bundleNonzero (2 * (r + 1)) E) (2 * r + 2)).hom ≫
        relativeSingularCohomologyToOrdinary ℤ (bundleNonzero (2 * (r + 1)) E) (2 * r + 2) ≫
          singularCohomologyPullback ℤ (bundleZeroSection (2 * (r + 1)) E) (2 * r + 2) =
      TauCeti.eulerClass (singularCoefficient ℤ) ℤ (singularCoefficient ℤ) F G (2 * r + 2) ≫
        (integerAbs L X (2 * r + 2)).hom := by
    rw [eulerClass_def, ← Category.assoc (integerIso _ _ _).hom, integer_forget,
      Category.assoc, integer_abs_natural, ← Category.assoc,
      ← TopPair.singularCohomologyπ_naturality, Category.assoc,
      ← Category.assoc (TopCat.singularCohomologyMap _ _),
      ← TopCat.singularCohomologyMap_comp, hz]
    exact (Category.assoc _ _ _).symm
  have hint : (integerAbs L X (2 * r + 2)).hom (complexEulerClass F G hF) =
      orientationSign (2 * r + 1) • cohomologyEulerClass ℤ (2 * (r + 1)) E o := by
    rw [complexEulerClass_def, VectorBundleOrientation.eulerClass_def]
    refine (ConcreteCategory.congr_hom hreturn (O.thomClass hF')).symm.trans ?_
    change singularCohomologyPullback ℤ (bundleZeroSection (2 * (r + 1)) E) (2 * (r + 1))
      (relativeSingularCohomologyToOrdinary ℤ (bundleNonzero (2 * (r + 1)) E) (2 * (r + 1)) u) = _
    rw [hu]
    refine (congrArg _ (map_zsmul _ _ _)).trans (map_zsmul _ _ _)
  refine (congrArg (singularCohomologyRationalization X (2 * r + 2)) hint).trans
    ((map_zsmul _ _ _).trans (congrArg (orientationSign (2 * r + 1) • ·) ?_))
  exact cohomologyEulerClass_rationalization o

end EulerComparison
end IndexInterop
