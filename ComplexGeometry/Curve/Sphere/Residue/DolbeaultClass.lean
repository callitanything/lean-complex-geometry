module

public import ComplexGeometry.Curve.Residue.Trace.Residue
public import ComplexGeometry.Curve.Sphere.Residue.LogClass

/-!
# The logarithmic density in Dolbeault cohomology

Let `ρ = χ(|z|²)` be a cutoff on the Riemann sphere. The form `-∂̄ρ ∧ dz/z` is a closed
form of type `(1,1)`. With the coordinate `w = e z` its class is `-e(1)⁻¹` times the
class of the principal part `dz/z`. For the standard coordinate it is the negative of
this class. The sign comes from the comparison of Dolbeault classes with connecting
maps, `ANNSComparison.FormSheaf.encodedEquiv_classOf` in degree one.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold Metric Opposite
open scoped ContDiff Manifold Topology Real
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation
open ComplexGeometry.LineCocycle ComplexGeometry.SerreDuality ComplexGeometry.ANNSComparison
open ComplexGeometry.ResidueTrace

namespace ComplexGeometry.RiemannSphere

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

-- The charts of the sphere use the topology of `ℂ` as a normed field. A second path to
-- it, through C*-algebras, makes the comparison of terms on the sphere very slow.
attribute [-instance] CommCStarAlgebra.toNormedCommRing

variable (e : ℂ ≃L[ℂ] (Fin 1 → ℂ))

/-- The punctured disc of radius two. -/
abbrev puncturedDisc : Opens RiemannSphere := coordinateDisc origin 2 ⊓ pointComplement origin

theorem mem_puncturedDisc {x : RiemannSphere} : x ∈ puncturedDisc ↔
    ∃ z : ℂ, x = ↑z ∧ ‖z‖ < 2 ∧ z ≠ 0 := by
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    induction x using OnePoint.rec with
    | infty => exact absurd h₁ (by simp [affine])
    | coe z =>
      refine ⟨z,rfl,?_,fun h ↦ h₃ (h ▸ rfl)⟩
      have h : z ∈ ball (0 : ℂ) 2 := h₂
      rwa [mem_ball_zero_iff] at h
  · rintro ⟨z,rfl,h,hz⟩
    refine ⟨⟨by simp [affine],?_⟩,fun h ↦ hz (OnePoint.coe_injective h)⟩
    change z ∈ ball (0 : ℂ) 2
    rwa [mem_ball_zero_iff]

/-- The form `dz/z` as a canonical section, read in the coordinate `w = e z`. -/
def logSection : ((canonicalLine ℂ RiemannSphere).restrict puncturedDisc).sections :=
  ⟨fun x ↦ (e 1 0)⁻¹ * (affine x.val)⁻¹,by
    rw [LineCocycle.mem_sections_iff_at_index]
    intro x
    obtain ⟨z,hx,-,hz⟩ := mem_puncturedDisc.mp x.property
    have ha : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (affine : RiemannSphere → ℂ) x.val := by
      rw [hx]
      exact contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (↑z : RiemannSphere))
        (mem_chart_source ℂ (↑z : RiemannSphere))
    have hne : affine x.val ≠ 0 := by rw [hx]; exact hz
    have h : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun y : puncturedDisc ↦ (e 1 0)⁻¹ * (affine y.val)⁻¹) x :=
      contMDiffAt_const.mul ((ha.comp x contMDiff_subtypeVal.contMDiffAt).inv₀ hne)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    obtain ⟨u,hy,-,-⟩ := mem_puncturedDisc.mp y.property
    change transition ℂ y.val x.val y.val * _ = _
    rw [hy,hx,transition_affine,one_mul]⟩

theorem coeff_logSection (x : puncturedDisc) :
    ((canonicalLine ℂ RiemannSphere).restrict puncturedDisc).coeff (logSection e).val origin x =
      (e 1 0)⁻¹ * (affine x.val)⁻¹ := by
  obtain ⟨z,hx,-,-⟩ := mem_puncturedDisc.mp x.property
  change transition ℂ x.val origin x.val * _ = _
  rw [hx,transition_affine,one_mul]
  change (e 1 0)⁻¹ * (affine x.val)⁻¹ = _
  rw [hx]

/-- Every class of degree one of the canonical line is a multiple of the logarithmic class. -/
theorem eq_smul_sphereLogClass (ξ : (canonicalLine ℂ RiemannSphere).cohomology 1) :
    ξ = serreTrace RiemannSphere ξ • sphereLogClass := by
  let K := canonicalLine ℂ RiemannSphere
  have ht : (K.homLine K).IsTrivial := isTrivial_homLine_iff.mpr ⟨Iso.refl K⟩
  have hd : Module.finrank ℂ (K.cohomology 1) = 1 :=
    K.finrank_hom_canonicalLine.symm.trans ht.finrank_eq_one
  have hn : sphereLogClass ≠ 0 := fun h ↦ by
    have := serreTrace_sphereLogClass
    rw [h,map_zero] at this
    exact zero_ne_one this
  obtain ⟨a,rfl⟩ := (finrank_eq_one_iff_of_ne_zero' sphereLogClass hn).mp hd ξ
  rw [map_smul,serreTrace_sphereLogClass,smul_eq_mul,mul_one]

/-- The class whose trace by integration is `2πi`. -/
private theorem eq_of_canonicalTrace (ξ : (canonicalLine ℂ RiemannSphere).cohomology 1)
    (h : canonicalTrace ℂ RiemannSphere e ξ = 2 * π * Complex.I * e 1 0 * (e 1 0)⁻¹) :
    ξ = -((e 1 0)⁻¹ • sphereLogClass) := by
  have hp : (2 * π * Complex.I * e 1 0 : ℂ) ≠ 0 :=
    mul_ne_zero Complex.two_pi_I_ne_zero (PlaneResidue.apply_one_ne_zero e)
  rw [canonicalTrace_eq_serreTrace,LinearMap.smul_apply,smul_eq_mul] at h
  have ht : serreTrace RiemannSphere ξ = -(e 1 0)⁻¹ := by
    apply mul_left_cancel₀ hp
    linear_combination -h
  rw [eq_smul_sphereLogClass ξ,ht,neg_smul]

/-- The value of `∂̄(-ρ dz/z)` on the punctured disc. -/
private theorem point_annulus {χ : ℝ → ℝ} (hs : ContDiff ℝ ∞ χ)
    (c₁ : (ScalarForm.trivialLine (coordinateAtlas ℂ RiemannSphere e)).Form (pointComplement origin) 1 0)
    (τ : (ScalarForm.trivialLine (coordinateAtlas ℂ RiemannSphere e)).Form ⊤ 1 1)
    (hc₁ : (ScalarForm.trivialLine (coordinateAtlas ℂ RiemannSphere e)).dbar (pointComplement origin) 1 0 c₁ =
      (ScalarForm.trivialLine (coordinateAtlas ℂ RiemannSphere e)).restrictForm 1 1 le_top τ)
    (hv : ∀ x ∈ puncturedDisc, ∀ i, Form.point c₁
      (ScalarForm.display (chartDisplay RiemannSphere e origin puncturedDisc)) x i =
        (-(χ (‖chartAt ℂ origin x‖ ^ 2) : ℂ) * ((e 1 0)⁻¹ * (chartAt ℂ origin x)⁻¹)) •
          OneVariable.dw)
    {z : ℂ} (hx : (↑z : RiemannSphere) ∈ puncturedDisc) (hz : z ≠ 0) (i : Fin 1) :
    Form.point τ (ScalarForm.display (chartDisplay RiemannSphere e origin ⊤)) (↑z : RiemannSphere) i =
      (-((deriv χ (‖z‖ ^ 2) : ℝ) : ℂ) / (Complex.normSq (e 1 0) : ℂ)) •
        (Bidegree.basisGen .anti (0 : Fin 1) * OneVariable.dw) := by
  let A := ScalarForm.trivialLine (coordinateAtlas ℂ RiemannSphere e)
  let D := chartDisplay RiemannSphere e origin puncturedDisc
  let d := ScalarForm.display D
  let x : RiemannSphere := ↑z
  have hb : x ∈ d.base := (mem_chartDisplay RiemannSphere e).mpr ⟨hx.1.1,hx⟩
  let b : A.Inside (pointComplement origin) := ⟨d,fun _ h ↦ h.2.2⟩
  let Ω : Opens (ComplexTangent.H 1) := D.domain
  let G : ℂ → ℂ := fun y ↦ (-(χ (‖y‖ ^ 2) : ℂ)) * ((e 1 0)⁻¹ * y⁻¹)
  -- the coefficient of `c₁` in the coordinate `w`
  have hc : ∀ w ∈ Ω, Bidegree.evaluate Ω w (c₁.val b i) = (G ∘ e.symm) w • OneVariable.dw := by
    intro w hw
    have hbw : D.e.symm w ∈ d.base := D.from_domain hw
    have hew : D.e (D.e.symm w) = w := D.e.right_inv hw.1
    have hV : D.e.symm w ∈ puncturedDisc := hbw.2
    have h₁ := (Form.point_eq c₁ d b.property hbw i).symm.trans (hv _ hV i)
    exact (congrArg (fun u ↦ Bidegree.evaluate Ω u (c₁.val b i)) hew.symm).trans h₁
  have hw : e z ∈ Ω := D.to_domain hb
  have hz' : e.symm (e z) = z := e.symm_apply_apply z
  obtain ⟨hG,hD⟩ := PlaneResidue.Db_logCoefficient hs (e 1 0)⁻¹ hz
  have h₁ := OneVariable.evaluate_onForms (c₁.val b i) (G ∘ e.symm) hc hw
  rw [PlaneResidue.Db_coordinates e G (e z) (hz'.symm ▸ hG),hz',hD] at h₁
  -- the form on the annulus is `∂̄ c₁`
  have h₂ : Form.point τ (ScalarForm.display (chartDisplay RiemannSphere e origin ⊤)) x i =
      Form.point τ d x i :=
    point_chartDisplay RiemannSphere e τ hb i
  have h₃ : Form.point τ d x i = Form.point (A.dbar (pointComplement origin) 1 0 c₁) d x i := by
    rw [hc₁]
    exact (Form.point_restrict _ _ le_top hb (b.property hb) i).symm
  have h₄ := Form.point_eq (A.dbar (pointComplement origin) 1 0 c₁) d b.property hb i
  refine h₂.trans (h₃.trans (h₄.trans (h₁.trans ?_)))
  congr 1
  rw [Complex.normSq_eq_conj_mul_self,map_inv₀]
  have hc₀ := PlaneResidue.apply_one_ne_zero e
  have hc₀' : (starRingEnd ℂ) (e 1 0) ≠ 0 := (map_ne_zero _).mpr hc₀
  field_simp

/-- The form `-∂̄ρ ∧ dz/z` for `ρ = χ(|z|²)`, its values and its class. In the coordinate
`w = e z` it is `-χ'(|z|²) |e(1)|⁻² dw̄ ∧ dw`, that is, `-χ'(|z|²) dz̄ ∧ dz`. The stated
values determine the form. Its integral is `2πi`. Its class is `-e(1)⁻¹` times the class of the principal part
`dz/z`, hence the negative of this class for the standard coordinate. -/
theorem exists_logForm (χ : ℝ → ℝ) (hs : ContDiff ℝ ∞ χ) (h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1)
    (h₁ : ∀ t : ℝ, 1 ≤ t → χ t = 0) :
    ∃ τ : closedDolbeaultForms (ScalarForm.trivialLine (coordinateAtlas ℂ RiemannSphere e)) 1 1,
      (∀ (z : ℂ) (i : Fin 1), Form.point τ.val
        (ScalarForm.display (chartDisplay RiemannSphere e origin ⊤)) (↑z : RiemannSphere) i =
          (-((deriv χ (‖z‖ ^ 2) : ℝ) : ℂ) / (Complex.normSq (e 1 0) : ℂ)) •
            (Bidegree.basisGen .anti (0 : Fin 1) * OneVariable.dw)) ∧
      (∀ (a : (ScalarForm.trivialLine (coordinateAtlas ℂ RiemannSphere e)).Display), infinity ∈ a.base → ∀ i,
        Form.point τ.val a infinity i = 0) ∧
      canonicalTrace ℂ RiemannSphere e (canonicalDolbeaultEquiv ℂ RiemannSphere e 1
        (dolbeaultClass τ)) = 2 * π * Complex.I ∧
      canonicalDolbeaultEquiv ℂ RiemannSphere e 1 (dolbeaultClass τ) = -((e 1 0)⁻¹ • sphereLogClass) := by
  let χ' : ℂ → ℝ := fun z ↦ χ (‖z‖ ^ 2)
  have hχ' : ContDiff ℝ ∞ χ' := hs.comp (contDiff_norm_sq ℝ)
  have ho : chartAt ℂ origin origin = 0 := rfl
  have hc := PlaneResidue.apply_one_ne_zero e
  have h₀' : χ' =ᶠ[𝓝 (chartAt ℂ origin origin)] 1 := by
    have ht : Tendsto (fun z : ℂ ↦ ‖z‖ ^ 2) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun z : ℂ ↦ ‖z‖ ^ 2 := by fun_prop
      simpa using h.tendsto 0
    exact ht.eventually h₀
  have h₁' : ∀ z, z ∉ closedBall (chartAt ℂ origin origin) 1 → χ' z = 0 := fun z hz ↦ by
    rw [ho,mem_closedBall_zero_iff,not_le] at hz
    exact h₁ _ (by nlinarith)
  obtain ⟨τ,c₀,c₁,hc₀,hc₁,-,hv,hτ,ht⟩ := exists_cutoffForm e (p := origin) (R := 2) (s := 1) (by norm_num)
    (subset_univ _) (by norm_num) hχ' h₀' h₁' (k := fun z ↦ (e 1 0)⁻¹ * z⁻¹)
    (fun z _ hz ↦ analyticAt_const.mul (analyticAt_id.inv hz)) (logSection e) (coeff_logSection e)
  have hr : TauCeti.Contour.residue (fun z ↦ (e 1 0)⁻¹ * z⁻¹) (chartAt ℂ origin origin) =
      (e 1 0)⁻¹ := by
    rw [ho]
    simpa only [sub_zero] using TauCeti.Contour.residue_const_mul_sub_inv (e 1 0)⁻¹ 0
  have hann := fun z ↦ point_annulus e (z := z) hs c₁ τ.val hc₁ hv
  clear hc₀ hc₁ hv
  refine ⟨τ,?_,?_,?_,?_⟩
  · intro z i
    let x : RiemannSphere := ↑z
    let d := ScalarForm.display (chartDisplay RiemannSphere e origin ⊤)
    have hxd : x ∈ (chartDisplay RiemannSphere e origin ⊤).base :=
      (mem_chartDisplay RiemannSphere e).mpr ⟨by simp [x,affine],trivial⟩
    by_cases hx : x ∈ puncturedDisc
    · obtain ⟨z',hz',-,hz⟩ := mem_puncturedDisc.mp hx
      obtain rfl : z = z' := OnePoint.coe_injective hz'
      exact hann z hx hz i
    · refine (hτ d x hxd hx i).trans ?_
      have hd : deriv χ (‖z‖ ^ 2) = 0 := by
        have he : ∃ a : ℝ, χ =ᶠ[𝓝 (‖z‖ ^ 2)] fun _ ↦ a := by
          by_cases hz : z = 0
          · refine ⟨1,?_⟩
            rw [hz,norm_zero,zero_pow two_ne_zero]
            exact h₀
          · have h₂ : 2 ≤ ‖z‖ := not_lt.mp fun h ↦ hx (mem_puncturedDisc.mpr ⟨z,rfl,h,hz⟩)
            refine ⟨0,?_⟩
            filter_upwards [lt_mem_nhds (show (1 : ℝ) < ‖z‖ ^ 2 by nlinarith)] with t ht
            exact h₁ t ht.le
        obtain ⟨a,ha⟩ := he
        rw [ha.deriv_eq,deriv_const]
      rw [hd,Complex.ofReal_zero,neg_zero,zero_div,zero_smul]
  · intro a ha i
    refine hτ a infinity ha (fun h ↦ ?_) i
    obtain ⟨z,hz,-⟩ := mem_puncturedDisc.mp h
    exact OnePoint.infty_ne_coe z hz
  · refine ht.trans ?_
    rw [hr]
    exact mul_inv_cancel_right₀ hc _
  · let ξ := canonicalDolbeaultEquiv ℂ RiemannSphere e 1 (dolbeaultClass τ)
    have h : canonicalTrace ℂ RiemannSphere e ξ = 2 * π * Complex.I * e 1 0 * (e 1 0)⁻¹ := by
      refine ht.trans ?_
      rw [hr]
    exact eq_of_canonicalTrace e ξ h

end ComplexGeometry.RiemannSphere
