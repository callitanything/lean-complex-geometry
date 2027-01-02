module

import ComplexGeometry.Topology.Cohomology.CechDeRham.Correction
import ComplexGeometry.Topology.Cohomology.CechDeRham.Primitive
public import ComplexGeometry.Sheaf.Comparison.Real.SingularHolomorphic
public import ComplexGeometry.Manifold.OneForm.Cohomology.ComplexPeriods
import ComplexGeometry.Topology.Homology.Singular.SingularPairing
public import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import TauCeti.Topology.Algebra.Module.ComplexSmulI
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The image of an integral class in the cohomology of holomorphic functions

Let the values of an integral class of degree two be the periods of a closed form without a
component of type `(0, 2)`. Then the class is zero in the second cohomology of the sheaf of
holomorphic functions. The functions that integrate the differences of local primitives become
holomorphic after a correction by solutions of the equation for `∂̄`.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.Singular
open TauCeti TopologicalSpace Filter Set CategoryTheory Opposite
open ANNS ANNS.AlgebraicTopology ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge Comparison
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

local notation "J₀" => TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M

omit [T2Space M] in
/-- A smooth function with values in `ℂ` whose real derivative is complex linear near a point is
holomorphic at the point. -/
theorem contMDiffAt_of_complexLinear {h : M → ℂ} {x : M}
    (hs : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ h y)
    (hl : ∀ᶠ y in 𝓝 x, ∀ v : E, mvfderiv 𝓘(ℝ, E) h y (Complex.I • v : E) =
      Complex.I * mvfderiv 𝓘(ℝ, E) h y v) : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ h x := by
  let c := chartAt E x
  let F : E → ℂ := h ∘ c.symm
  have hx : c x ∈ c.target := mem_chart_target E x
  have ht : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have := c.continuousAt_symm hx
    rwa [ContinuousAt, c.left_inv (mem_chart_source E x)] at this
  have hd : ∀ᶠ w in 𝓝 (c x), DifferentiableAt ℂ F w := by
    filter_upwards [ht.eventually hs, ht.eventually hl, c.open_target.mem_nhds hx] with w h₁ h₂ hw
    have hc : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) c.symm w :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (n := ∞) (x := x)).contMDiffAt
        (c.open_target.mem_nhds hw)).mdifferentiableAt (by simp)
    have hcr : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm w :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞) (x := x)).contMDiffAt
        (c.open_target.mem_nhds hw)).mdifferentiableAt (by simp)
    have hm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) h (c.symm w) := h₁.mdifferentiableAt (by simp)
    have hF : DifferentiableAt ℝ F w := (hm.comp w hcr).differentiableAt
    have he (v : E) : fderiv ℝ F w v =
        mvfderiv 𝓘(ℝ, E) h (c.symm w) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) c.symm w v) := by
      have h₃ := DFunLike.congr_fun (mfderiv_comp w hm hcr) v
      rw [mfderiv_eq_fderiv] at h₃
      refine h₃.trans ?_
      exact congrArg (mvfderiv 𝓘(ℝ, E) h (c.symm w))
        (MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ hc v)
    refine (differentiableAt_iff_restrictScalars ℝ hF).mpr ?_
    have hI (v : E) : fderiv ℝ F w (Complex.I • v) = Complex.I • fderiv ℝ F w v := by
      rw [he, he, smul_eq_mul, ← h₂]
      exact congrArg (mvfderiv 𝓘(ℝ, E) h (c.symm w))
        ((mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) c.symm w).map_smul Complex.I v)
    refine ⟨(fderiv ℝ F w).complexOfMapISmul hI, ?_⟩
    ext v
    exact congrFun (ContinuousLinearMap.coe_complexOfMapISmul (fderiv ℝ F w) hI) v
  obtain ⟨W, hW, ho, hxW⟩ := mem_nhds_iff.mp hd
  have ha : AnalyticAt ℂ F (c x) := DifferentiableOn.analyticAt_of_finiteDimensional
    (fun w hw ↦ (hW hw).differentiableWithinAt) (ho.mem_nhds hxW)
  refine contMDiffAt_iff.mpr ⟨hs.self_of_nhds.continuousAt, ?_⟩
  simp only [extChartAt, mfld_simps]
  exact ha.contDiffAt.contDiffWithinAt

include E in
omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- An integral Čech cocycle that represents a given singular class. -/
theorem exists_cech_representative [ParacompactSpace M] (a : SingularCohomology M ℤ 2) :
    ∃ (ι : Type) (U : ι → Opens (TopCat.of M)) (hU : iSup U = ⊤) (z : A (GX (TopCat.of M) ℤ) U 2)
      (hz : d (GX (TopCat.of M) ℤ) U 2 z = 0), toSingular hU ℤ 2 (cl z hz) = a := by
  let e := SingularEdge.sheaf (X := TopCat.of M) (locallyContractible_of_real_model E M) ℤ 2
  obtain ⟨g, hg⟩ := (global_bijective (GX (TopCat.of M) ℤ) 2).2 (e.symm a)
  obtain ⟨D, w, hw⟩ := global_rep (GX (TopCat.of M) ℤ) 2 g
  obtain ⟨z, hz, rfl⟩ := cl_surj w
  refine ⟨_, D.family, D.total, z, hz, ?_⟩
  rw [← SingularEdge.sheaf_kappa (locallyContractible_of_real_model E M) D.total,
    ← global_apply, hw, hg]
  exact e.apply_symm_apply a

omit [FiniteDimensional ℂ E] [T2Space M] in
theorem complexFormOfParts_apply {k : ℕ} (a b : SmoothForm 𝓘(ℝ, E) M ℝ k) (y : M)
    (v : Fin k → E) : (complexFormOfParts (a, b)).val y v = a.val y v + Complex.I * b.val y v := by
  have h₁ : (SmoothForm.mapCoeff Complex.ofRealCLM a).val y v = a.val y v := by
    rw [SmoothForm.coe_mapCoeff]
    exact RoughForm.mapCoeff_apply _ _ y v
  have h₂ : (SmoothForm.mapCoeff (Complex.I • Complex.ofRealCLM : ℝ →L[ℝ] ℂ) b).val y v =
      Complex.I * b.val y v := by
    rw [SmoothForm.coe_mapCoeff]
    exact RoughForm.mapCoeff_apply _ _ y v
  exact congrArg₂ (· + ·) h₁ h₂

/-- **Correction on a member of a cover.** Let `φ` be a form with values in `ℂ` of degree two whose
component of type `(0, 2)` is zero, with real part `dα` on an open subset and imaginary part `dη`.
Then near every point of the subset there is a smooth function `G` such that `dG - α - iη` is
complex linear. -/
theorem exists_member_correction (φ : SmoothForm 𝓘(ℝ, E) M ℂ 2)
    (hφ : (J₀).typeProjection 0 2 φ = 0) {U : Opens M} (α : SmoothForm 𝓘(ℝ, E) U ℝ 1)
    (η : SmoothForm 𝓘(ℝ, E) M ℝ 1)
    (hα : SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal
      (SmoothForm.mapCoeff Complex.reCLM φ) = mextDerivₗ 𝓘(ℝ, E) 1 α)
    (hη : SmoothForm.mapCoeff Complex.imCLM φ = mextDerivₗ 𝓘(ℝ, E) 1 η) {x : M} (hx : x ∈ U) :
    ∃ (G : M → ℂ) (V : Opens M) (hV : V ≤ U), x ∈ V ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ G ∧
      ∀ (y : M) (hy : y ∈ V) (v : E),
        mvfderiv 𝓘(ℝ, E) G y (Complex.I • v : E) - (α.val ⟨y, hV hy⟩ ![(Complex.I • v : E)] +
          Complex.I * η.val y ![(Complex.I • v : E)]) =
        Complex.I * (mvfderiv 𝓘(ℝ, E) G y v -
          (α.val ⟨y, hV hy⟩ ![v] + Complex.I * η.val y ![v])) := by
  obtain ⟨B₀, hB₀⟩ := exists_form_eq_near α hx
  let B := complexFormOfParts (B₀, η)
  have hB : ∀ᶠ y in 𝓝 x, ((J₀).typeProjection 0 2 (mextDerivₗ 𝓘(ℝ, E) 1 B)).val y = 0 := by
    have hd : ∀ᶠ y in 𝓝 x, (mextDerivₗ 𝓘(ℝ, E) 1 B).val y = φ.val y := by
      filter_upwards [eventually_eventually_nhds.mpr hB₀, U.isOpen.mem_nhds hx] with y hy hyU
      have hz : ∀ᶠ z in 𝓝 (⟨y, hyU⟩ : U), (SmoothForm.mpullback (Subtype.val : U → M)
          contMDiff_subtypeVal B₀).val z = α.val z := by
        filter_upwards [continuous_subtypeVal.continuousAt.eventually hy] with z hz
        exact ContinuousAlternatingMap.ext fun v ↦ (mpullback_subtypeVal_apply B₀ z v).trans
          (hz z.property v)
      have h₁ := mextDeriv_congr_of_eventuallyEq hz
      have h₂ (v : Fin 2 → E) : (mextDerivₗ 𝓘(ℝ, E) 1 B₀).val y v =
          (SmoothForm.mapCoeff Complex.reCLM φ).val y v := by
        rw [← mpullback_subtypeVal_apply (U := U) _ ⟨y, hyU⟩,
          ← mpullback_subtypeVal_apply (U := U) _ ⟨y, hyU⟩, hα,
          ← SmoothForm.mextDerivₗ_mpullback]
        rw [mextDerivₗ_apply, mextDerivₗ_apply]
        exact DFunLike.congr_fun h₁ v
      refine ContinuousAlternatingMap.ext fun v ↦ ?_
      rw [mextDeriv_complexFormOfParts]
      refine (complexFormOfParts_apply (E := E) _ _ y v).trans ?_
      rw [h₂, ← hη]
      exact (complexFormOfParts_apply (E := E) _ _ y v).symm.trans
        (congrArg (fun ψ : SmoothForm 𝓘(ℝ, E) M ℂ 2 ↦ ψ.val y v) (complexFormOfParts_re_im φ))
    filter_upwards [hd] with y hy
    rw [SmoothAlmostComplexStructure.coe_typeProjection]
    have h₀ := congrArg (fun ψ : SmoothForm 𝓘(ℝ, E) M ℂ 2 ↦ ψ.val y) hφ
    rw [SmoothAlmostComplexStructure.coe_typeProjection] at h₀
    exact (congrArg (((J₀).toEndomorphism y).typeProjection 0 2) hy).trans h₀
  obtain ⟨G, hG⟩ := exists_function_complexLinear B hB
  obtain ⟨W, hW, ho, hxW⟩ := mem_nhds_iff.mp (hG.and hB₀)
  refine ⟨fun y ↦ G.val y 0, ⟨W ∩ U, ho.inter U.isOpen⟩, fun y hy ↦ hy.2, ⟨hxW, hx⟩, ?_, ?_⟩
  · have : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
    have hs := G.isSmoothForm
    rw [RoughForm.eq_ofFunction G.val, isSmoothForm_ofFunction_iff] at hs
    exact hs
  · intro y hy v
    have h₁ := (hW hy.1).1 v
    have h₂ (w : E) : (mextDerivₗ 𝓘(ℝ, E) 0 G - B).val y ![w] =
        mvfderiv 𝓘(ℝ, E) (fun y ↦ G.val y 0) y w -
          (α.val ⟨y, hy.2⟩ ![w] + Complex.I * η.val y ![w]) := by
      have h₃ : (mextDerivₗ 𝓘(ℝ, E) 0 G).val y ![w] =
          mvfderiv 𝓘(ℝ, E) (fun y ↦ G.val y 0) y w := by
        rw [mextDerivₗ_apply]
        conv_lhs => rw [RoughForm.eq_ofFunction G.val]
        rw [mextDeriv_ofFunction]
        rfl
      have h₄ : B.val y ![w] = α.val ⟨y, hy.2⟩ ![w] + Complex.I * η.val y ![w] := by
        rw [← (hW hy.1).2 hy.2 ![w]]
        exact complexFormOfParts_apply _ _ y _
      rw [← h₃, ← h₄]
      rfl
    rw [h₂, h₂] at h₁
    exact h₁

include E in
omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The value of the class of the real cocycle on integral homology is the value of the integral
class. -/
theorem evalSingular_real [ParacompactSpace M] {ι : Type} {U : ι → Opens (TopCat.of M)}
    (hU : iSup U = ⊤) (z : A (GX (TopCat.of M) ℤ) U 2) (hz : d (GX (TopCat.of M) ℤ) U 2 z = 0)
    (hc : d (GX (TopCat.of M) ℝ) U 2 (cm U (coefficient (TopCat.of M)
      (Int.castAddHom ℝ).toIntLinearMap) 2 z) = 0) (u : IntegralHomology M 2) :
    evalSingular M ℝ 2 (toSingular (X := TopCat.of M) hU ℝ 2 (cl _ hc)) u =
      (evalSingular M ℤ 2 (toSingular (X := TopCat.of M) hU ℤ 2 (cl z hz)) u : ℝ) := by
  have hM := locallyContractible_of_real_model E M
  have h : toSingular (X := TopCat.of M) hU ℝ 2 (cl _ hc) =
      ANNS.Integral.SimplicialCochains.ordinaryCoefficientMap
        (ANNS.SmallSingular.singular (TopCat.of M)) (Int.castAddHom ℝ).toIntLinearMap 2
          (toSingular (X := TopCat.of M) hU ℤ 2 (cl z hz)) := by
    rw [← SingularEdge.sheaf_kappa hM hU, ← SingularEdge.sheaf_kappa hM hU,
      ← SingularEdge.sheaf_natural hM, ← kappa_natural, cl_cm]
  rw [h]
  exact evalSingular_coeff _ _ u

/-- **An integral class with no part of type `(0, 2)`.** If the complex values of an integral class
are the periods of a closed form `φ` whose component of type `(0, 2)` is zero, then the image of the
class in the second cohomology of the sheaf of holomorphic functions is zero. -/
theorem singularToHolomorphic_eq_zero [ParacompactSpace M] [SigmaCompactSpace M]
    (a : SingularCohomology M ℤ 2)
    (φ : complexClosedForms E M 2) (hφ : (J₀).typeProjection 0 2 φ.val = 0)
    (h : ∀ u, complexDeRhamPeriodEquiv E M 2 (Submodule.Quotient.mk φ) u =
      (evalSingular M ℤ 2 a u : ℂ)) :
    singularToHolomorphic E M (Int.castAddHom ℂ) 2 a = 0 := by
  obtain ⟨ι, U, hU, z, hz, rfl⟩ := exists_cech_representative (E := E) a
  let c := cm U (coefficient (TopCat.of M) (Int.castAddHom ℝ).toIntLinearMap) 2 z
  have hc : d (GX (TopCat.of M) ℝ) U 2 c = 0 := by rw [d_cm, hz, map_zero]
  let σ := complexClosedCoeff Complex.reCLM φ
  let τ := complexClosedCoeff Complex.imCLM φ
  have hp (u : IntegralHomology M 2) : deRhamPeriodEquiv E M 2 (deRhamCohomology.mk 𝓘(ℝ, E) 2 σ) u =
        (evalSingular M ℤ 2 (toSingular (X := TopCat.of M) hU ℤ 2 (cl z hz)) u : ℝ) ∧
      deRhamPeriodEquiv E M 2 (deRhamCohomology.mk 𝓘(ℝ, E) 2 τ) u = 0 := by
    have h₁ := (complexPeriodAddEquiv_mk 2 φ u).symm.trans (h u)
    have hr := congrArg Complex.re h₁
    have hi := congrArg Complex.im h₁
    simp at hr hi
    exact ⟨hr, hi⟩
  have hτ : deRhamCohomology.mk 𝓘(ℝ, E) 2 τ = 0 := (deRhamPeriodEquiv E M 2).injective
    ((AddMonoidHom.ext fun u ↦ (hp u).2).trans (map_zero _).symm)
  have hτ' : τ.val ∈ LinearMap.range (mextDerivₗ 𝓘(ℝ, E) (M := M) (F := ℝ) 1) := by
    rw [← exactForms_succ]
    exact (deRhamCohomology.mk_eq_zero_iff 𝓘(ℝ, E) 2 τ).mp hτ
  obtain ⟨η, hη⟩ := hτ'
  obtain ⟨α, f, hα, hf, hfc⟩ := exists_local_data hU c hc σ fun u ↦
    (hp u).1.trans (evalSingular_real (E := E) hU z hz hc u).symm
  have hm (x : M) : ∃ i, x ∈ U i := Opens.mem_iSup.mp (hU.ge (Opens.mem_top x))
  choose i hi using hm
  choose G V hV hxV hG hl using fun x ↦ exists_member_correction φ.val hφ (α (i x)) η
    (hα (i x)) hη.symm (hi x)
  let H (x y p : M) : ℂ := (f (i x) (i y) p : ℂ) - G y p + G x p
  have hH (x y p : M) (hx : p ∈ V x) (hy : p ∈ V y) : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (H x y) p := by
    have hd (q : M) (hqx : q ∈ V x) (hqy : q ∈ V y) := transition_deriv σ.val (α (i x)) (α (i y))
      (hα (i x)) (hα (i y)) (f (i x) (i y)) (hf (i x) (i y)) (hV x hqx) (hV y hqy)
    have hn : ∀ᶠ q in 𝓝 p, q ∈ V x ∧ q ∈ V y :=
      ((V x).isOpen.eventually_mem hx).and ((V y).isOpen.eventually_mem hy)
    have hs (q : M) (hqx : q ∈ V x) (hqy : q ∈ V y) :
        ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun p ↦ (f (i x) (i y) p : ℂ)) q :=
      Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp q (hd q hqx hqy).1
    refine contMDiffAt_of_complexLinear ?_ ?_
    · filter_upwards [hn] with q ⟨hqx, hqy⟩
      exact ((hs q hqx hqy).sub (hG y q)).add (hG x q)
    · filter_upwards [hn] with q ⟨hqx, hqy⟩ v
      have hD (w : E) : mvfderiv 𝓘(ℝ, E) (H x y) q w =
          ((α (i y)).val ⟨q, hV y hqy⟩ ![w] - (α (i x)).val ⟨q, hV x hqx⟩ ![w] : ℝ) -
            mvfderiv 𝓘(ℝ, E) (G y) q w + mvfderiv 𝓘(ℝ, E) (G x) q w := by
        have h₁ := ((hs q hqx hqy).mdifferentiableAt (by simp)).hasMFDerivAt
        have h₂ := (((hG y) q).mdifferentiableAt (by simp)).hasMFDerivAt
        have h₃ := (((hG x) q).mdifferentiableAt (by simp)).hasMFDerivAt
        have h₄ := DFunLike.congr_fun ((h₁.sub h₂).add h₃).mfderiv w
        have h₅ := DFunLike.congr_fun (mfderiv_comp q (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ))
          (I'' := 𝓘(ℝ, ℂ)) (g := ((↑) : ℝ → ℂ)) (f := f (i x) (i y))
          (Complex.ofRealCLM.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp) _)
          ((hd q hqx hqy).1.mdifferentiableAt (by simp))) w
        have h₆ : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) ((↑) : ℝ → ℂ) (f (i x) (i y) q) = Complex.ofRealCLM := by
          rw [mfderiv_eq_fderiv]
          exact Complex.ofRealCLM.fderiv
        have h₇ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun p ↦ (f (i x) (i y) p : ℂ)) q w =
            ((mvfderiv 𝓘(ℝ, E) (f (i x) (i y)) q w : ℝ) : ℂ) :=
          h₅.trans (DFunLike.congr_fun h₆ _)
        rw [← (hd q hqx hqy).2 w, ← h₇]
        exact h₄
      have h₁ := hl x q hqx v
      have h₂ := hl y q hqy v
      rw [hD, hD]
      push_cast
      linear_combination h₁ - h₂
  have hVU : iSup V = ⊤ := top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxV x⟩
  let r : Refinement U V := ⟨i, hV⟩
  have hz' : d (GX (TopCat.of M) ℤ) V 2 (pull (GX (TopCat.of M) ℤ).obj r 2 z) = 0 := by
    rw [d_pull r z, hz, map_zero]
  rw [singularToHolomorphic_cover, ← kappa_refine r hU hVU, cl_pull, ← kappa_natural, cl_cm]
  rw [(cl_zero_iff _ _).mpr ?_, map_zero]
  let b : A (holomorphicAdditiveSheaf E M) V 1 := fun t ↦
    let W : Opens M := meet (X := TopCat.of M) V t
    (⟨fun p : W ↦ -H (t 0) (t 1) p.val, fun p ↦ (contMDiffAt_subtype_iff.mpr
      (hH _ _ _ (p.property 0) (p.property 1))).neg⟩ : HolomorphicFunction E W)
  refine ⟨b, ?_⟩
  funext t
  let W : Opens M := meet (X := TopCat.of M) V t
  refine ContMDiffMap.ext fun p : W ↦ ?_
  let ev : S (holomorphicAdditiveSheaf E M).obj (meet (X := TopCat.of M) V t) →+ ℂ :=
    { toFun := fun g ↦ (show HolomorphicFunction E W from g) p
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hb := congrArg ev (ANNS.ChapterII.OrderedCech.coboundary_apply
    (holomorphicAdditiveSheaf E M).obj V 1 b t)
  rw [map_sum, Fin.sum_univ_three, map_zsmul, map_zsmul, map_zsmul] at hb
  refine hb.trans ?_
  have hv (k : Fin 3) (a b' : Fin 3) (h₀ : k.succAbove 0 = a) (h₁ : k.succAbove 1 = b') :
      ev (res (holomorphicAdditiveSheaf E M).obj (meet_le V k.succAbove t) (b (t ∘ k.succAbove))) =
        -H (t a) (t b') p.val := by
    subst h₀ h₁
    rfl
  have h₀ := hv 0 1 2 rfl rfl
  have h₁ := hv 1 0 2 rfl rfl
  have h₂ := hv 2 0 1 rfl rfl
  have hq := hfc (fun k ↦ i (t k)) p.val fun k ↦ hV _ (p.property k)
  have hg : ev (cm V (constantToHolomorphic E M (Int.castAddHom ℂ)) 2
      (pull (GX (TopCat.of M) ℤ).obj r 2 z) t) =
        ((c fun k ↦ i (t k)).val ⟨p.val, fun k ↦ hV _ (p.property k)⟩ : ℂ) := by
    have h₃ : (c fun k ↦ i (t k)).val ⟨p.val, fun k ↦ hV _ (p.property k)⟩ =
        (((z fun k ↦ i (t k)).val ⟨p.val, fun k ↦ hV _ (p.property k)⟩ : ℤ) : ℝ) := rfl
    rw [h₃, Complex.ofReal_intCast]
    rfl
  refine Eq.trans ?_ hg.symm
  have hq' := congrArg (fun x : ℝ ↦ (x : ℂ)) hq
  push_cast at hq'
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg _ h₀) (congrArg _ h₁))
    (congrArg _ h₂)).trans ?_
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_one_smul,
    neg_one_sq, H]
  linear_combination -hq'

end ComplexGeometry.Singular
