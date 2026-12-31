module
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
public import ComplexGeometry.LineBundle.Section.Power.PowerSectionCoeff
public import ComplexGeometry.Fibration.Parameter.FiberParameterGerm
public import ComplexGeometry.Manifold.Extension.LocalPowerRoot
public import ComplexGeometry.Manifold.Germ.AnalyticChart

/-! # A local power equation for a primitive fiber -/

public noncomputable section
open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open LineCocycle CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [PreconnectedSpace X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p) (b : B)
  {x : X} (hx : p x = b)

include hx in
/-- The local power coordinate is a unit times a coefficient of the primitive fiber section. -/
theorem primitiveFiber_local_power_coeff :
    ∃ g r : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x ∧ g x = 0 ∧
      (¬ ∀ᶠ y in 𝓝 x, g y = 0) ∧
      (∀ᶠ y in 𝓝 x, curveParameter b (p y) = g y ^ fiberMultiplicity hp hs b) ∧
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ r x ∧ r x ≠ 0 ∧
      g = r * (primitiveFiberLine hp hs b).coeff (primitiveFiberSection hp hs b).val
        ((primitiveFiberLine hp hs b).indexAt x) := by
  let n := fiberMultiplicity hp hs b
  have hn : 0 < n := fiberMultiplicity_pos hp hs b
  let L := primitiveFiberLine hp hs b
  let K := (line (point b)).pullback hp
  let v := primitiveFiberSection hp hs b
  let u := fiberDivisorSection hp b
  obtain ⟨e,he⟩ := primitiveFiberLine_power hp hs b
  have he' : e.symm.hom.mapSections (L.powSection v n) = u := by
    change e.sectionsEquiv.symm (L.powSection v n) = u
    rw [← he]
    exact e.sectionsEquiv.symm_apply_apply u
  have hi : x ∈ L.domain (L.indexAt x) := L.mem_domain x
  have hj : x ∈ K.domain b := by
    change p x ∈ (line (point b)).domain b
    rw [hx]
    exact (line (point b)).mem_domain b
  obtain ⟨h,hh,hh0,heq⟩ := exists_unit_coeff_of_mapSections_powSection v e.symm.hom
    hi hj (e.symm.ne_zero x) he'
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (L.coeff v.val (L.indexAt x)) x :=
    L.mem_sections_iff_at_index.mp v.property x
  obtain ⟨r,hr⟩ := exists_local_power_root hn (eventually_contMDiffAt_scalar hh) hh0
  let g : X → ℂ := fun y ↦ r y * L.coeff v.val (L.indexAt x) y
  have hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x := (hr.self_of_nhds).1.mul hc
  have hpow : ∀ᶠ y in 𝓝 x, curveParameter b (p y) = g y ^ n := by
    filter_upwards [heq,hr,(K.domain b).isOpen.mem_nhds hj] with y hy hyr hyK
    have hc' : K.coeff u.val b y = curveParameter b (p y) := by
      change (line (point b)).coeff (distinguished (point b)) b (p y) = _
      have h := coeff_distinguished (point b) (point_nonneg b) (a := b) (x := p y) hyK
      simpa only [show ((point b) b).toNat = 1 by simp [point,locallyFinsuppWithin.single_apply],pow_one] using h
    rw [← hc', hy, show g y ^ n = r y ^ n * L.coeff v.val (L.indexAt x) y ^ n by simp [g,mul_pow], hyr.2.2]
  have hg0 : g x = 0 := by
    apply eq_zero_of_pow_eq_zero
    rw [← hpow.self_of_nhds,hx,curveParameter_self]
  have hnon : ¬ ∀ᶠ y in 𝓝 x, g y = 0 := by
    intro hzero
    obtain ⟨c,hc⟩ := exists_ne b
    obtain ⟨z,hz⟩ := hs c
    have hd := dense_fiberDivisorSection hp b ⟨z, by rw [hz]; exact hc⟩
    have hsrc : ∀ᶠ y in 𝓝 x, p y ∈ (chartAt ℂ b).source := by
      apply (hp x).continuousAt.eventually
      rw [hx]
      exact (chartAt ℂ b).open_source.mem_nhds (mem_chart_source ℂ b)
    obtain ⟨V,hV,hVo,hxV⟩ := mem_nhds_iff.mp ((hpow.and hzero).and hsrc)
    obtain ⟨y,hy,hyV⟩ := hd.exists_mem_open hVo ⟨x,hxV⟩
    have h := hV hyV
    have hpar : curveParameter b (p y) = 0 := by rw [h.1.1,h.1.2,zero_pow hn.ne']
    exact hy ((fiberDivisorSection_zero_iff hp b y).mpr ((curveParameter_eq_zero_iff h.2).mp hpar))
  exact ⟨g,r,hg,hg0,hnon,hpow,(hr.self_of_nhds).1,(hr.self_of_nhds).2.1,rfl⟩

include hx in
/-- The preferred base parameter pulls back locally to a power of a holomorphic function. -/
theorem primitiveFiber_local_power :
    ∃ g : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x ∧ g x = 0 ∧
      (¬ ∀ᶠ y in 𝓝 x, g y = 0) ∧ ∀ᶠ y in 𝓝 x, curveParameter b (p y) = g y ^ fiberMultiplicity hp hs b := by
  obtain ⟨g,r,hg,hg0,hnon,hpow,hr,hr0,hgr⟩ := primitiveFiber_local_power_coeff hp hs b hx
  exact ⟨g,hg,hg0,hnon,hpow⟩
end ComplexGeometry
