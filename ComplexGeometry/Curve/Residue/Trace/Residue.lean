module

public import ComplexGeometry.Curve.Residue.Trace.MittagLeffler
public import ComplexGeometry.Curve.SerreDuality.PrincipalParts
public import ComplexGeometry.Sheaf.HolomorphicDeRham.Representative
public import ComplexGeometry.Sheaf.Duality.Trace
import ComplexGeometry.Curve.Residue.Trace.Connecting

/-!
# The trace by integration and the residue trace

On a compact connected curve the trace by integration is `-2πi e(1)` times the residue
trace. The sign comes from the comparison of Dolbeault classes with connecting maps,
`ANNSComparison.FormSheaf.encodedEquiv_classOf` in degree one. The factor `e(1)` comes
from reading sections of the canonical line in the coordinate `e z`.
-/

@[expose] public noncomputable section

open TopologicalSpace IsManifold CategoryTheory CategoryTheory.Limits Opposite Set Filter Metric
open scoped ContDiff Manifold Topology Real
open TauCeti.RiemannSurface TauCeti.Topology ComplexGeometry.CechComparison
open ComplexGeometry.CurveDivisor ComplexGeometry.LineCocycle ComplexGeometry.SerreDuality
open TauCeti

namespace ComplexGeometry.ResidueTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} (L : LineCocycle ℂ M ι)

/-- The coefficient of a section in the chart at `p`, as a function of the coordinate. -/
def chartCoefficient {V : Opens M} (s : (L.restrict V).sections) (p : ι) (z : OpenPartialHomeomorph M ℂ)
    (w : ℂ) : ℂ :=
  HolomorphicDeRham.representative ((L.restrict V).coeff s.val p) (z.symm w)

omit [T2Space M] [CompactSpace M] in
private theorem analyticAt_chartCoefficient {V : Opens M} (s : ((canonicalLine ℂ M).restrict V).sections)
    (p : M) {w : ℂ} (hw : w ∈ (chartAt ℂ p).target) (hV : (chartAt ℂ p).symm w ∈ V) :
    AnalyticAt ℂ (chartCoefficient (canonicalLine ℂ M) s p (chartAt ℂ p)) w := by
  let z := chartAt ℂ p
  let K := (canonicalLine ℂ M).restrict V
  let F : M → ℂ := HolomorphicDeRham.representative (K.coeff s.val p)
  have hx : z.symm w ∈ z.source := z.map_target hw
  have hF : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ F (z.symm w) := by
    refine (contMDiffAt_subtype_iff (x := (⟨z.symm w,hV⟩ : V))).mp ?_
    have hs := ((K.mem_sections_iff).mp s.property p ⟨z.symm w,hV⟩ hx).contMDiffAt
      ((K.domain p).isOpen.mem_nhds hx)
    refine hs.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    exact HolomorphicDeRham.representative_apply _ y.property
  have h := (analyticAt_symm_curveChart_iff p hx).mpr hF
  rwa [z.right_inv hw] at h

variable [ConnectedSpace M] (e : ℂ ≃L[ℂ] (Fin 1 → ℂ))
  (D : Function.locallyFinsupp M ℤ) (i : (CurveDivisor.line D).Iso (canonicalLine ℂ M))

omit [ConnectedSpace M] in
/-- Let `f` be a function on a disc with the principal parts `μ`, and `a` its restriction
outside the center, bounded by `D`. The residue at the center of the coefficient of the
canonical section given by `a` is the local residue pairing of the principal part. -/
theorem residue_chartCoefficient {E : TauCeti.AlgebraicGeometry.WeilDivisor M} (hE : toWeil D ≤ E)
    (μ : PrincipalParts.boundedBy (toWeil D) E) {p : M} {R : ℝ} (hR₀ : 0 < R)
    (f : (divisorSheaf E).obj.obj (op (coordinateDisc p R)))
    (hf : (principalPartsMap (toWeil D) E).hom.app (op (coordinateDisc p R)) f =
      (principalPartsSheaf (toWeil D) E).obj.map (homOfLE le_top).op (principalSection μ))
    (a : (divisorSheaf (toWeil D)).obj.obj (op (coordinateDisc p R ⊓ pointComplement p)))
    (ha : (divisorSheafMapOfLE hE).hom.app (op (coordinateDisc p R ⊓ pointComplement p)) a =
      (divisorSheaf E).obj.map (homOfLE inf_le_left).op f) :
    TauCeti.Contour.residue (chartCoefficient (canonicalLine ℂ M)
      (show ((canonicalLine ℂ M).restrict (coordinateDisc p R ⊓ pointComplement p)).sections from
        (divisorMap D i).hom.app (op (coordinateDisc p R ⊓ pointComplement p)) a) p (chartAt ℂ p))
          (chartAt ℂ p p) =
      LocalPrincipalPart.residuePairing (toWeil D) p ((μ : PrincipalParts (toWeil D)) p)
        (identitySection D i) := by
  let z := chartAt ℂ p
  let V := coordinateDisc p R ⊓ pointComplement p
  let κ : ((canonicalLine ℂ M).restrict V).sections := (divisorMap D i).hom.app (op V) a
  let k := chartCoefficient (canonicalLine ℂ M) κ p z
  have hpd : p ∈ coordinateDisc p R := ⟨mem_chart_source ℂ p,mem_ball_self hR₀⟩
  let f' := divisorSheafSectionsEquiv E (coordinateDisc p R) f
  -- the principal part of `f` at `p`
  have hm : (μ : PrincipalParts (toWeil D)) p = Submodule.Quotient.mk (divisorSections.toChartGerm E (coordinateDisc p R) ⟨p,hpd⟩ f') := by
    have h := congrArg (fun s ↦ (principalPartsSheafSectionsEquiv (toWeil D) E (coordinateDisc p R) s ⟨p,hpd⟩ :
      LocalPrincipalPart (toWeil D) p)) hf
    rw [principalPartsMap_app_apply,principalSection_value] at h
    exact h.symm
  let η := differentialSections.toOneForm (-toWeil D) (identitySection D i)
  let φ := divisorSections.toChartGerm E (coordinateDisc p R) ⟨p,hpd⟩ f'
  let ψ := differentialSections.toChartGerm (-toWeil D) p (identitySection D i)
  let P : ℂ → ℂ := (Subtype.val.extend f'.val (0 : M → ℂ) ∘ z.symm) * η.coeff z
  have hP : ((φ * ψ : meromorphicGerms ℂ (z p)) : Germ (𝓝[≠] (z p)) ℂ) = (P : Germ (𝓝[≠] (z p)) ℂ) := by
    rw [Subring.coe_mul,divisorSections.coe_toChartGerm,differentialSections.coe_toChartGerm]
    rfl
  have hkP : k =ᶠ[𝓝[≠] (z p)] P := by
    -- near `p` the divisors vanish outside `p`
    have ho : z.target ∩ z.symm ⁻¹' (coordinateDisc p R : Set M) ∈ 𝓝 (z p) :=
      (z.isOpen_inter_preimage_symm (coordinateDisc p R).isOpen).mem_nhds
        ⟨z.map_source (mem_chart_source ℂ p),by
          rw [mem_preimage,z.left_inv (mem_chart_source ℂ p)]
          exact hpd⟩
    have ht : Tendsto z.symm (𝓝[≠] (z p)) (𝓝[≠] p) := by
      have hc := z.continuousAt_symm (z.map_source (mem_chart_source ℂ p))
      rw [ContinuousAt,z.left_inv (mem_chart_source ℂ p)] at hc
      refine tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds,?_⟩
      filter_upwards [nhdsWithin_le_nhds ho,self_mem_nhdsWithin] with w hw hwp h
      have h' : z.symm w = p := h
      exact hwp (by
        rw [← h',z.right_inv hw.1]
        rfl)
    filter_upwards [nhdsWithin_le_nhds ho,self_mem_nhdsWithin,
      ht.eventually ((toWeil D).eventually_eq_zero_nhdsNE p),
      ht.eventually (E.eventually_eq_zero_nhdsNE p),
      nhdsWithin_le_nhds (canonicalLine_coeff_oneForm η p)] with w hw hwp hD hE₀ hη
    have hwx : z.symm w ≠ p := fun h ↦ hwp (by
      rw [← h,z.right_inv hw.1]
      rfl)
    let x : V := ⟨z.symm w,hw.2,hwx⟩
    have hD' : D x.val = 0 := hD
    have hv := divisorMap_value i hE inf_le_left a f ha x hD' (le_of_eq hE₀)
    have hk' : k w = ((canonicalLine ℂ M).restrict V).coeff κ.val p x :=
      HolomorphicDeRham.representative_apply _ x.property
    have h₁ : k w = (canonicalLine ℂ M).factor x.val p x.val * (i.hom.val x.val * f'.val ⟨x.val,hw.2⟩) :=
      hk'.trans (congrArg ((canonicalLine ℂ M).factor x.val p x.val * ·) hv)
    have h₂ : η.coeff z w = (canonicalLine ℂ M).factor x.val p x.val * i.hom.val x.val := by
      refine hη.symm.trans ?_
      exact congrArg ((canonicalLine ℂ M).factor x.val p x.val * ·)
        (oneFormCoefficients_identitySection D i hD')
    have h₃ : Subtype.val.extend f'.val (0 : M → ℂ) (z.symm w) = f'.val ⟨x.val,hw.2⟩ :=
      Subtype.val_injective.extend_apply f'.val 0 ⟨x.val,hw.2⟩
    change k w = Subtype.val.extend f'.val (0 : M → ℂ) (z.symm w) * η.coeff z w
    rw [h₁,h₂,h₃]
    ring
  obtain ⟨g,hg,hgm⟩ := meromorphicGerms.exists_mk (φ * ψ)
  have hgP : g =ᶠ[𝓝[≠] (z p)] P := by
    refine Germ.coe_eq.mp ?_
    rw [← hP,← hgm,meromorphicGerms.coe_mk]
  refine Eq.trans ?_ (congrArg (fun m ↦ LocalPrincipalPart.residuePairing (toWeil D) p m
    (identitySection D i)) hm).symm
  rw [LocalPrincipalPart.residuePairing_mk]
  refine Eq.trans ?_ (congrArg (meromorphicGerms.residue (z p)) hgm)
  rw [meromorphicGerms.residue_mk]
  exact Contour.residue_congr_nhdsNE (hkP.trans hgP.symm)

omit [ConnectedSpace M] in
open scoped Classical in
/-- The trace by integration of the class of a principal part at `p`. -/
theorem canonicalTrace_mittagLeffler (p : M) (m : LocalPrincipalPart (toWeil D) p) :
    canonicalTrace ℂ M e (divisorCechEquivOfIso D i 1
      (mittagLefflerConnecting (toWeil D) (DFinsupp.single p m))) =
        -(2 * π * Complex.I * e 1 0 *
          LocalPrincipalPart.residuePairing (toWeil D) p m (identitySection D i)) := by
  let z := chartAt ℂ p
  let μ : PrincipalParts (toWeil D) := DFinsupp.single p m
  let E := PrincipalParts.boundingDivisor μ
  let μ' : PrincipalParts.boundedBy (toWeil D) E := ⟨μ,PrincipalParts.mem_boundedBy_boundingDivisor μ⟩
  have hE : toWeil D ≤ E := PrincipalParts.le_boundingDivisor μ
  have hμ (x : M) (hx : x ≠ p) : (μ' : PrincipalParts (toWeil D)) x = 0 := DFinsupp.single_eq_of_ne hx
  have hT : ((principalPartsSequence hE).map forgetSheaf).ShortExact :=
    Sheaf.shortExact_map_sheafCompose_forget₂_moduleCat (principalPartsSequence_shortExact hE)
  obtain ⟨R,hR₀,hR,f,hf⟩ := exists_local_function μ' p
  obtain ⟨a,ha⟩ := exists_difference hE μ' hμ f hf
  let V := coordinateDisc p R ⊓ pointComplement p
  let κ : ((canonicalLine ℂ M).restrict V).sections := (divisorMap D i).hom.app (op V) a
  let k := chartCoefficient (canonicalLine ℂ M) κ p z
  have hres := residue_chartCoefficient D i hE μ' hR₀ f hf a ha
  rw [show (μ' : PrincipalParts (toWeil D)) p = m from DFinsupp.single_eq_same] at hres
  have hr : coordinateDisc p (R / 2) ≤ coordinateDisc p R := fun x hx ↦
    ⟨hx.1,ball_subset_ball (by linarith) hx.2⟩
  let V₂ := coordinateDisc p (R / 2) ⊓ pointComplement p
  have hV : V₂ ≤ V := inf_le_inf_right _ hr
  let T := (principalPartsSequence hE).map forgetSheaf
  let t : T.X₃.obj.obj (op ⊤) := principalSection μ'
  let b₀ : T.X₂.obj.obj (op (coordinateDisc p (R / 2))) := (divisorSheaf E).obj.map (homOfLE hr).op f
  let a₂ : T.X₁.obj.obj (op V₂) := (divisorSheaf (toWeil D)).obj.map (homOfLE hV).op a
  have hk : ∀ w ∈ closedBall (z p) (R / 2), w ≠ z p → AnalyticAt ℂ k w := by
    intro w hw hwp
    have hwR : w ∈ ball (z p) R := closedBall_subset_ball (by linarith) hw
    have hwt : w ∈ z.target := hR (ball_subset_closedBall hwR)
    refine analyticAt_chartCoefficient κ p hwt ⟨⟨z.map_target hwt,?_⟩,fun h ↦ hwp ?_⟩
    · change z (z.symm w) ∈ ball (z p) R
      rwa [z.right_inv hwt]
    · have h' : z.symm w = p := h
      rw [← h',z.right_inv hwt]
  have h₀ : T.g.hom.app (op (coordinateDisc p (R / 2))) b₀ =
      ANNS.ChapterII.OrderedCech.res T.X₃.obj le_top t := by
    have hn := ConcreteCategory.congr_hom ((principalPartsMap (toWeil D) E).hom.naturality
      (homOfLE hr).op) f
    let Pr := (principalPartsSheaf (toWeil D) E).obj
    refine hn.trans ((congrArg (Pr.map (homOfLE hr).op) hf).trans ?_)
    exact (ConcreteCategory.congr_hom (Pr.map_comp (homOfLE le_top).op (homOfLE hr).op)
      (principalSection μ')).symm
  have h₁ : T.g.hom.app (op (pointComplement p)) 0 = ANNS.ChapterII.OrderedCech.res T.X₃.obj le_top t :=
    (map_zero _).trans (principalSection_pointComplement μ' hμ).symm
  have h₂ : T.f.hom.app (op V₂) a₂ = ANNS.ChapterII.OrderedCech.res T.X₂.obj inf_le_left b₀ -
      ANNS.ChapterII.OrderedCech.res T.X₂.obj inf_le_right (0 : T.X₂.obj.obj (op (pointComplement p))) := by
    let Q := (divisorSheaf E).obj
    have hn := ConcreteCategory.congr_hom ((divisorSheafMapOfLE hE).hom.naturality (homOfLE hV).op) a
    have hc {A B : Opens (TopCat.of M)} (h : A ≤ B) (h' : B ≤ coordinateDisc p R) :
        Q.map (homOfLE h).op (Q.map (homOfLE h').op f) = Q.map (homOfLE (h.trans h')).op f :=
      (ConcreteCategory.congr_hom (Q.map_comp (homOfLE h').op (homOfLE h).op) f).symm
    rw [map_zero,sub_zero]
    refine hn.trans ((congrArg (Q.map (homOfLE hV).op) ha).trans ?_)
    exact (hc hV inf_le_left).trans (hc inf_le_left hr).symm
  have h := canonicalTrace_connecting e (p := p) (R := R / 2) (by linarith)
    ((closedBall_subset_closedBall (by linarith)).trans hR) (k := k) hk hT (divisorMap D i) t b₀ 0
      h₀ h₁ a₂ h₂ ?_
  · rw [mittagLeffler_eq i hE μ' hT]
    refine h.trans ?_
    rw [hres]
  · intro x
    have hx : x.val ∈ V := hV x.property
    have hz : z.symm (z x.val) = x.val := z.left_inv x.property.1.1
    have hzx : z.symm (z x.val) ∈ V := hz.symm ▸ hx
    have hs : (divisorMap D i).hom.app (op V₂) a₂ =
        (additiveSheaf (canonicalLine ℂ M).moduleSheaf).obj.map (homOfLE hV).op
          ((divisorMap D i).hom.app (op V) a) :=
      ConcreteCategory.congr_hom ((divisorMap D i).hom.naturality (homOfLE hV).op) a
    refine (congrArg (fun s : ((canonicalLine ℂ M).restrict V₂).sections ↦
      ((canonicalLine ℂ M).restrict V₂).coeff s.val p x) hs).trans ?_
    refine Eq.trans ?_ (HolomorphicDeRham.representative_apply _ hzx).symm
    change ((canonicalLine ℂ M).restrict V).coeff κ.val p ⟨x.val,hx⟩ = _
    exact congrArg (((canonicalLine ℂ M).restrict V).coeff κ.val p) (Subtype.ext hz.symm)

end ComplexGeometry.ResidueTrace

namespace ComplexGeometry.SerreDuality

open ResidueTrace

/-- On a compact connected Hausdorff curve the trace by integration is `-2πi e(1)` times the residue
trace. The sign is that of `ANNSComparison.FormSheaf.encodedEquiv_classOf` in degree one. For the
standard coordinate `e(1) = 1`. -/
theorem canonicalTrace_eq_serreTrace {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (e : ℂ ≃L[ℂ] (Fin 1 → ℂ)) :
    canonicalTrace ℂ M e = (-(2 * π * Complex.I * e 1 0)) • serreTrace M := by
  classical
  obtain ⟨D,i,_⟩ := (canonicalLine ℂ M).exists_serreDualityOfIso
  let Ψ : PrincipalParts (toWeil D) →ₗ[ℂ] (canonicalLine ℂ M).cohomology 1 :=
    (divisorCechEquivOfIso D i 1).toLinearMap.comp (mittagLefflerConnecting (toWeil D))
  have hΨ : Function.Surjective Ψ :=
    (divisorCechEquivOfIso D i 1).surjective.comp (mittagLefflerConnecting_surjective (toWeil D))
  have h : (canonicalTrace ℂ M e).comp Ψ =
      ((-(2 * π * Complex.I * e 1 0)) • serreTrace M).comp Ψ := by
    refine DFinsupp.lhom_ext fun p m ↦ ?_
    refine (canonicalTrace_mittagLeffler e D i p m).trans ?_
    change _ = (-(2 * π * Complex.I * e 1 0)) • serreTrace M (divisorCechEquivOfIso D i 1
      (mittagLefflerConnecting (toWeil D) (DFinsupp.single p m)))
    rw [serreTrace_mittagLeffler,PrincipalParts.residuePairing_single,smul_eq_mul,neg_mul]
  ext x
  obtain ⟨y,rfl⟩ := hΨ x
  exact LinearMap.congr_fun h y

end ComplexGeometry.SerreDuality
