module

public import ComplexGeometry.Curve.Orientation.LogDifferential
public import ComplexGeometry.Curve.Orientation.RealOrientation
import ComplexGeometry.Manifold.OneForm.Cohomology.DeRhamConnecting
public import TauCeti.Geometry.Manifold.Complex.Integration
public import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
public import TauCeti.Topology.OpenPartialHomeomorph.Support
-- The contribution of one singularity to the residue theorem is not exported, so the proof
-- reads the vendored module.
import all TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Theorem
public import ComplexGeometry.Curve.Residue.Trace.Disc
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Topology.Sheaves.Presheaf
public import TauCeti.Geometry.Manifold.DeRham.Basic

/-!
# A form concentrated near a point

Let `η` be the real part of `dz / (2πi z)` near a point `p`. For a cutoff `χ` that is one
near `p`, the form `d((1 - χ) η)` is smooth and has support near `p`. Its integral for the
complex orientation is one. On the complement of `p` it is `d(-χ η)`, so its periods are
those of `η` on the image under the connecting map.
-/

@[expose] public noncomputable section

open Filter Function IsManifold Metric Set TopologicalSpace
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace ComplexGeometry.CurveOrientation

open ANNS.LineClass ResidueTrace Singular TauCeti TauCeti.RiemannSurface

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] (p : B)

/-- A function on the plane, read in the preferred chart at `p` and extended by zero. -/
def extendFromChart (w : ℂ → ℝ) : B → ℝ := (chartAt ℂ p).source.indicator (w ∘ chartAt ℂ p)

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem extendFromChart_of_mem (w : ℂ → ℝ) {x : B} (hx : x ∈ (chartAt ℂ p).source) :
    extendFromChart p w x = w (chartAt ℂ p x) := indicator_of_mem hx _

variable [T2Space B]

theorem contMDiff_extendFromChart {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (ht : tsupport w ⊆ (chartAt ℂ p).target) : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ (extendFromChart p w) := by
  have := (chartAt ℂ p).contMDiff_indicator_comp_extend (I := 𝓘(ℝ,ℂ)) (n := ∞)
    (chart_mem_maximalAtlas p) hw hc (by simpa using ht)
  simpa [extendFromChart] using this

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem tsupport_extendFromChart {w : ℂ → ℝ} (hc : HasCompactSupport w)
    (ht : tsupport w ⊆ (chartAt ℂ p).target) :
    tsupport (extendFromChart p w) ⊆ (chartAt ℂ p).symm '' tsupport w :=
  (chartAt ℂ p).tsupport_indicator_comp_subset_image hc ht

omit [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] in
theorem mpullback_val_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    {W : Opens B} (γ : RoughForm 𝓘(ℝ,ℂ) B F k) (x : W) :
    mpullback 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : W → B) γ x = γ x.val := by
  ext v
  rw [mpullback_apply]
  simp only [Manifold.mfderiv_subtype_val_apply]
  rfl

omit [T2Space B] in
/-- Restrict a complex form to an open set where it is smooth. -/
def restrictForm {W : Opens B} (γ : RoughForm 𝓘(ℝ,ℂ) B ℂ 1)
    (h : ∀ x ∈ W, ContMDiffAt 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ [⋀^Fin 1]→L[ℝ] ℂ)) ∞
      (fun y ↦ Bundle.TotalSpace.mk' (ℂ [⋀^Fin 1]→L[ℝ] ℂ) y (γ y)) x) :
    SmoothForm 𝓘(ℝ,ℂ) W ℂ 1 :=
  ⟨mpullback 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Subtype.val : W → B) γ,
    ((isSmoothForm_def _ _).mpr fun x ↦ (h x.val x.property).mpullback_form
      (n := ∞) (contMDiff_subtypeVal x) (by simp)).mem_smoothBundleForms⟩

omit [T2Space B] in
theorem restrictForm_apply {W : Opens B} (γ : RoughForm 𝓘(ℝ,ℂ) B ℂ 1) (h) (x : W) :
    (restrictForm (W := W) γ h).val x = γ x.val := mpullback_val_apply γ x

/-- A radius `r` such that the closed disc of radius `2r` about `p` lies in the target of the
preferred chart. The cutoffs `inner`, `middle` and `outer` are defined from it. -/
structure CoordinateRadius where
  radius : ℝ
  pos : 0 < radius
  subset : closedBall (chartAt ℂ p p) (2 * radius) ⊆ (chartAt ℂ p).target

omit [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] in
theorem nonempty_coordinateRadius : Nonempty (CoordinateRadius p) := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))
  exact ⟨r / 2, by positivity, by rwa [mul_div_cancel₀ r two_ne_zero]⟩

namespace CoordinateRadius

variable {p} (c : CoordinateRadius p)

/-- The cutoff that is one near the point. -/
def inner : ContDiffBump (chartAt ℂ p p) :=
  ⟨c.radius / 4, c.radius / 2, by linarith [c.pos], by linarith [c.pos]⟩

/-- A cutoff that is one on the support of the first one. -/
def middle : ContDiffBump (chartAt ℂ p p) :=
  ⟨c.radius / 2, 3 * c.radius / 4, by linarith [c.pos], by linarith [c.pos]⟩

/-- A cutoff that is one on the disc. -/
def outer : ContDiffBump (chartAt ℂ p p) :=
  ⟨c.radius, 3 * c.radius / 2, c.pos, by linarith [c.pos]⟩

omit [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] in
theorem tsupport_subset (w : ContDiffBump (chartAt ℂ p p)) (h : w.rOut ≤ 2 * c.radius) :
    tsupport w ⊆ (chartAt ℂ p).target := by
  rw [w.tsupport_eq]
  exact (closedBall_subset_closedBall h).trans c.subset

theorem smooth_extendFromChart (w : ContDiffBump (chartAt ℂ p p)) (h : w.rOut ≤ 2 * c.radius) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ (extendFromChart p w) :=
  contMDiff_extendFromChart p w.contDiff w.hasCompactSupport (c.tsupport_subset w h)

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem tsupport_extendFromChart_subset (w : ContDiffBump (chartAt ℂ p p))
    (h : w.rOut ≤ 2 * c.radius) :
    tsupport (extendFromChart p w) ⊆ (chartAt ℂ p).source := by
  refine (tsupport_extendFromChart p w.hasCompactSupport (c.tsupport_subset w h)).trans ?_
  rintro _ ⟨z, hz, rfl⟩
  exact (chartAt ℂ p).map_target (c.tsupport_subset w h hz)

/-- The function that vanishes near the point and is `1 - χ` on the disc. It also vanishes
outside the chart, where the logarithmic differential is not smooth. -/
def psi (x : B) : ℝ := (1 - extendFromChart p c.inner x) * extendFromChart p c.outer x

theorem smooth_psi : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ c.psi :=
  (contMDiff_const.sub
    (c.smooth_extendFromChart _ (by change c.radius / 2 ≤ _; linarith [c.pos]))).mul
    (c.smooth_extendFromChart _ (by change 3 * c.radius / 2 ≤ _; linarith [c.pos]))

omit [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] in
theorem inner_eventually : ∀ᶠ x in 𝓝 p, extendFromChart p c.inner x = 1 := by
  have h := (chartAt ℂ p).continuousAt (mem_chart_source ℂ p) c.inner.eventuallyEq_one
  filter_upwards [h, (chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)] with x hx hs
  rw [extendFromChart_of_mem p _ hs]
  exact hx

theorem holomorphic_of_mem_tsupport {x : B} (hx : x ∈ tsupport c.psi) :
    (logDifferential p).HolomorphicAt x := by
  have hs : x ∈ (chartAt ℂ p).source :=
    c.tsupport_extendFromChart_subset c.outer (by change 3 * c.radius / 2 ≤ _; linarith [c.pos])
      (tsupport_mul_subset_right hx)
  refine holomorphicAt_logDifferential p hs fun h ↦ ?_
  subst h
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hx
  filter_upwards [c.inner_eventually] with y hy
  simp [psi, hy]

/-- The smooth form `(1 - χ) dz / (2πi z)`, cut off outside the disc. -/
def outerForm : SmoothForm 𝓘(ℝ,ℂ) B ℂ 1 :=
  have : IsManifold 𝓘(ℂ) 1 B := .of_le (n := ∞) (by simp)
  ⟨fun x ↦ c.psi x • (logDifferential p).toRoughForm x,
    (OneForm.isSmoothForm_smul_toRoughForm c.smooth_psi
      fun _ ↦ c.holomorphic_of_mem_tsupport).mem_smoothBundleForms⟩

theorem smoothAt_innerForm {x : B} (hx : x ≠ p) :
    ContMDiffAt 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ [⋀^Fin 1]→L[ℝ] ℂ)) ∞
      (fun y ↦ Bundle.TotalSpace.mk' (ℂ [⋀^Fin 1]→L[ℝ] ℂ) y
        (-extendFromChart p c.inner y • (logDifferential p).toRoughForm y)) x := by
  have : IsManifold 𝓘(ℂ) 1 B := .of_le (n := ∞) (by simp)
  have hr : c.inner.rOut ≤ 2 * c.radius := by
    change c.radius / 2 ≤ _
    linarith [c.pos]
  by_cases hs : x ∈ (chartAt ℂ p).source
  · exact ((c.smooth_extendFromChart _ hr).neg x).smul_section
      (OneForm.contMDiffAt_toRoughForm (holomorphicAt_logDifferential p hs hx))
  · have h0 : ∀ᶠ y in 𝓝 x, extendFromChart p c.inner y = 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hs (c.tsupport_extendFromChart_subset _ hr h)
    have hz := (isSmoothForm_def _ _).mp
      (IsSmoothForm.zero (I := 𝓘(ℝ,ℂ)) (M := B) (F := ℂ) (k := 1) ∞) x
    refine hz.congr_of_eventuallyEq ?_
    filter_upwards [h0] with y hy
    rw [hy, neg_zero]
    exact congrArg (Bundle.TotalSpace.mk' (ℂ [⋀^Fin 1]→L[ℝ] ℂ) y)
      (zero_smul ℝ ((logDifferential p).toRoughForm y))

omit [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] in
theorem psi_add_inner {x : B} (hx : x ∈ coordinateDisc p c.radius) :
    c.psi x + extendFromChart p c.inner x = 1 := by
  have h : extendFromChart p c.outer x = 1 := by
    rw [extendFromChart_of_mem p _ hx.1]
    exact c.outer.one_of_mem_closedBall (ball_subset_closedBall hx.2)
  rw [psi, h]
  ring

/-- The part of the logarithmic form in the disc. -/
def discForm : SmoothForm 𝓘(ℝ,ℂ) (coordinateDisc p c.radius) ℝ 1 :=
  SmoothForm.mapCoeff Complex.reCLM
    (SmoothForm.mpullback Subtype.val contMDiff_subtypeVal c.outerForm)

/-- The part of the logarithmic form on the complement of the point. -/
def complementForm : SmoothForm 𝓘(ℝ,ℂ) (pointComplement p) ℝ 1 :=
  SmoothForm.mapCoeff Complex.reCLM (restrictForm _ fun _ hx ↦ c.smoothAt_innerForm hx)

omit [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] in
private theorem re_smul_log (a : ℝ) (y : B) (v : Fin 1 → TangentSpace 𝓘(ℝ,ℂ) y) :
    Complex.reCLM ((a • (logDifferential p).toRoughForm y) v) =
      a * (logDifferential p y (v 0)).re := by
  change Complex.reCLM (a • ((logDifferential p).toRoughForm y v)) = _
  rw [OneForm.toRoughForm_apply, map_smul]
  rfl

omit [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] in
private theorem re_log (y : B) (v : Fin 1 → TangentSpace 𝓘(ℝ,ℂ) y) :
    Complex.reCLM ((logDifferential p).toRoughForm y v) = (logDifferential p y (v 0)).re := by
  rw [OneForm.toRoughForm_apply]
  rfl

theorem discForm_apply (x : coordinateDisc p c.radius)
    (v : Fin 1 → TangentSpace 𝓘(ℝ,ℂ) x) :
    c.discForm.val x v = c.psi x.val * (logDifferential p x.val (v 0)).re := by
  rw [discForm, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.coe_mpullback,
    mpullback_val_apply]
  exact re_smul_log _ x.val v

theorem complementForm_apply (x : pointComplement p)
    (v : Fin 1 → TangentSpace 𝓘(ℝ,ℂ) x) :
    c.complementForm.val x v =
      -extendFromChart p c.inner x.val * (logDifferential p x.val (v 0)).re := by
  rw [complementForm, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, restrictForm_apply]
  exact re_smul_log _ x.val v

/-- The logarithmic form on the punctured disc. -/
def puncturedForm : closedForms 𝓘(ℝ,ℂ)
    (coordinateDisc p c.radius ⊓ pointComplement p : Opens B) 1 :=
  have : IsManifold 𝓘(ℂ) 1 B := .of_le (n := ∞) (by simp)
  have hh : ∀ x ∈ coordinateDisc p c.radius ⊓ pointComplement p,
      (logDifferential p).HolomorphicAt x := fun x hx ↦
    holomorphicAt_logDifferential p hx.1.1 hx.2
  ⟨SmoothForm.mapCoeff Complex.reCLM (restrictForm (logDifferential p).toRoughForm
      fun x hx ↦ OneForm.contMDiffAt_toRoughForm (hh x hx)), by
    rw [mem_closedForms_iff_mextDerivₗ_eq_zero, SmoothForm.mextDerivₗ_mapCoeff]
    refine (congrArg _ (Subtype.ext (funext fun x ↦ ?_))).trans (map_zero _)
    rw [mextDerivₗ_apply]
    refine (mpullback_mextDeriv_at (contMDiff_subtypeVal (n := 2) x)
      (OneForm.contMDiffAt_toRoughForm (n := 1) (hh x.val x.property))).symm.trans ?_
    rw [mpullback_val_apply, OneForm.mextDeriv_toRoughForm_eq_zero (hh x.val x.property)]
    rfl⟩

theorem puncturedForm_apply (x : (coordinateDisc p c.radius ⊓ pointComplement p : Opens B))
    (v : Fin 1 → TangentSpace 𝓘(ℝ,ℂ) x) :
    c.puncturedForm.val.val x v = (logDifferential p x.val (v 0)).re := by
  rw [puncturedForm, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, restrictForm_apply]
  exact re_log x.val v

theorem difference :
    SmoothForm.mpullback (Opens.inclusion inf_le_left) (contMDiff_inclusion _) c.discForm -
      SmoothForm.mpullback (Opens.inclusion inf_le_right) (contMDiff_inclusion _)
        c.complementForm = c.puncturedForm.val := by
  apply Subtype.ext
  funext x
  ext v
  rw [Submodule.coe_sub, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, Pi.sub_apply,
    mpullback_inclusion_apply, mpullback_inclusion_apply]
  refine (congrArg₂ (· - ·) (c.discForm_apply (Opens.inclusion inf_le_left x) v)
    (c.complementForm_apply (Opens.inclusion inf_le_right x) v)).trans ?_
  refine Eq.trans ?_ (c.puncturedForm_apply x v).symm
  have h := c.psi_add_inner x.property.1
  change c.psi x.val * _ - -extendFromChart p c.inner x.val * _ = _
  rw [← sub_mul, sub_neg_eq_add, h, one_mul]

theorem exists_form : ∃ σ : closedForms 𝓘(ℝ,ℂ) B 2,
    SmoothForm.mpullback (Subtype.val : coordinateDisc p c.radius → B) contMDiff_subtypeVal
      σ.val = mextDerivₗ 𝓘(ℝ,ℂ) 1 c.discForm ∧
    SmoothForm.mpullback (Subtype.val : pointComplement p → B) contMDiff_subtypeVal σ.val =
      mextDerivₗ 𝓘(ℝ,ℂ) 1 c.complementForm :=
  exists_closedForms_of_primitives (coordinateDisc_sup_pointComplement c.pos) _ _
    (c.difference ▸ c.puncturedForm.property)

/-- The closed form `d((1 - χ) η)`, with support near the point. -/
def pointForm : closedForms 𝓘(ℝ,ℂ) B 2 := c.exists_form.choose

theorem pointForm_disc {x : B} (hx : x ∈ coordinateDisc p c.radius) :
    c.pointForm.val.val x =
      RoughForm.mapCoeff Complex.reCLM (mextDeriv c.outerForm.val) x := by
  have h := congrFun (congrArg Subtype.val c.exists_form.choose_spec.1) ⟨x, hx⟩
  rw [SmoothForm.coe_mpullback, mpullback_val_apply] at h
  have hd : (mextDerivₗ 𝓘(ℝ,ℂ) 1 c.discForm).val = RoughForm.mapCoeff Complex.reCLM
      (mextDeriv (mpullback 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Subtype.val c.outerForm.val)) := by
    unfold discForm
    rw [SmoothForm.mextDerivₗ_mapCoeff, SmoothForm.coe_mapCoeff, mextDerivₗ_apply,
      SmoothForm.coe_mpullback]
  rw [hd] at h
  refine h.trans ?_
  have he := mpullback_mextDeriv_at (φ := c.outerForm.val)
    (contMDiff_subtypeVal (n := 2) (⟨x, hx⟩ : coordinateDisc p c.radius))
    (((isSmoothForm_def _ _).mp c.outerForm.isSmoothForm x).of_le (by simp))
  rw [mpullback_val_apply] at he
  ext v
  exact (RoughForm.mapCoeff_apply _ _ _ v).trans
    ((congrArg (fun q ↦ Complex.reCLM (q v)) he.symm).trans
      (RoughForm.mapCoeff_apply Complex.reCLM (mextDeriv c.outerForm.val) x v).symm)

theorem pointForm_outside {x : B} (hx : x ∉ coordinateDisc p c.radius) :
    c.pointForm.val.val x = 0 := by
  have hp : x ∈ pointComplement p := by
    rintro rfl
    exact hx ⟨mem_chart_source ℂ x, mem_ball_self c.pos⟩
  have h := congrFun (congrArg Subtype.val c.exists_form.choose_spec.2) ⟨x, hp⟩
  rw [SmoothForm.coe_mpullback, mpullback_val_apply, mextDerivₗ_apply] at h
  refine h.trans ?_
  have hr : c.inner.rOut ≤ 2 * c.radius := by
    change c.radius / 2 ≤ _
    linarith [c.pos]
  have h0 : ∀ᶠ y in 𝓝 x, extendFromChart p c.inner y = 0 := by
    refine notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx ?_
    obtain ⟨z, hz, rfl⟩ := tsupport_extendFromChart p c.inner.hasCompactSupport
      (c.tsupport_subset _ hr) h
    have ht := c.tsupport_subset _ hr hz
    refine ⟨(chartAt ℂ p).map_target ht, ?_⟩
    change chartAt ℂ p ((chartAt ℂ p).symm z) ∈ ball (chartAt ℂ p p) c.radius
    rw [(chartAt ℂ p).right_inv ht]
    rw [c.inner.tsupport_eq] at hz
    exact closedBall_subset_ball (by change c.radius / 2 < _; linarith [c.pos]) hz
  have h1 : ∀ᶠ y : pointComplement p in 𝓝 ⟨x, hp⟩,
      c.complementForm.val y = (0 : RoughForm 𝓘(ℝ,ℂ) (pointComplement p) ℝ 1) y := by
    filter_upwards [(continuous_subtypeVal.tendsto (⟨x, hp⟩ : pointComplement p)).eventually h0]
      with y hy
    ext v
    rw [c.complementForm_apply, hy, neg_zero, zero_mul]
    rfl
  rw [mextDeriv_congr_of_eventuallyEq h1, mextDeriv_zero]
  rfl

/-- The integral of the form is one. -/
theorem integral_pointForm [CompactSpace B] :
    integralTopForm (realOrientation B) c.pointForm.val.val = 1 := by
  have : IsManifold 𝓘(ℂ) 1 B := .of_le (n := ∞) (by simp)
  have hsub : closedBall (chartAt ℂ p p) c.radius ⊆ (chartAt ℂ p).target :=
    (closedBall_subset_closedBall (by linarith [c.pos])).trans c.subset
  have h := OneForm.integralTopForm_smul_mapCoeff_mextDeriv_eq (p := p) Complex.reCLM
    (χ := c.inner) (θ := c.middle) (ψ := c.psi) (θX := extendFromChart p c.middle) hsub
    (fun y hy _ hp ↦ holomorphicAt_logDifferential p hy hp) le_rfl
    (by change 3 * c.radius / 4 ≤ _; linarith [c.pos])
    (fun z hz ↦ by
      have ht := hsub (ball_subset_closedBall hz)
      rw [psi, extendFromChart_of_mem p _ ((chartAt ℂ p).map_target ht),
        extendFromChart_of_mem p _ ((chartAt ℂ p).map_target ht), (chartAt ℂ p).right_inv ht,
        c.outer.one_of_mem_closedBall (ball_subset_closedBall hz), mul_one])
    (c.tsupport_extendFromChart_subset _ (by change 3 * c.radius / 4 ≤ _; linarith [c.pos]))
    (fun z hz ↦ by
      rw [extendFromChart_of_mem p _ ((chartAt ℂ p).map_target hz), (chartAt ℂ p).right_inv hz])
  rw [residue_logDifferential] at h
  have hv : Complex.reCLM (2 * Real.pi * Complex.I * period⁻¹) = 1 := by
    have : (2 * Real.pi * Complex.I : ℂ) = period := rfl
    rw [this, mul_inv_cancel₀ period_ne]
    rfl
  refine Eq.trans ?_ (h.trans hv)
  change integralTopForm _ _ = integralTopForm (realOrientation B) _
  congr 1
  funext x
  change _ = extendFromChart p c.middle x •
    RoughForm.mapCoeff Complex.reCLM (mextDeriv c.outerForm.val) x
  by_cases hx : x ∈ coordinateDisc p c.radius
  · rw [c.pointForm_disc hx, extendFromChart_of_mem p _ hx.1]
    by_cases hm : chartAt ℂ p x ∈ closedBall (chartAt ℂ p p) (c.radius / 2)
    · rw [c.middle.one_of_mem_closedBall hm, one_smul]
    · have hpsi : c.psi =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [(coordinateDisc p c.radius).isOpen.mem_nhds hx,
          (chartAt ℂ p).continuousAt hx.1 (isClosed_closedBall.isOpen_compl.mem_nhds hm)]
          with y hy hy'
        have h := c.psi_add_inner hy
        rw [extendFromChart_of_mem p _ hy.1, c.inner.zero_of_le_dist
          (not_le.mp (mt mem_closedBall.mpr hy')).le, add_zero] at h
        exact h
      have h0 : mextDeriv c.outerForm.val x = 0 :=
        OneForm.mextDeriv_smul_toRoughForm_eq_zero hpsi fun _ ↦
          holomorphicAt_logDifferential p hx.1 fun h ↦ hm (by
            rw [h]
            exact mem_closedBall_self (by linarith [c.pos]))
      have hz : RoughForm.mapCoeff Complex.reCLM (mextDeriv c.outerForm.val) x = 0 := by
        ext v
        rw [RoughForm.mapCoeff_apply, h0]
        exact map_zero _
      rw [hz, smul_zero]
  · rw [c.pointForm_outside hx]
    have h0 : extendFromChart p c.middle x = 0 := by
      by_cases hs : x ∈ (chartAt ℂ p).source
      · rw [extendFromChart_of_mem p _ hs]
        refine c.middle.zero_of_le_dist ?_
        have : c.radius ≤ dist (chartAt ℂ p x) (chartAt ℂ p p) :=
          not_lt.mp fun h ↦ hx ⟨hs, h⟩
        change 3 * c.radius / 4 ≤ _
        linarith [c.pos]
      · exact indicator_of_notMem hs _
    rw [h0, zero_smul]

end CoordinateRadius

end ComplexGeometry.CurveOrientation
