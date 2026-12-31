module
public import ComplexGeometry.LineBundle.Frame.LocalFrame
public import ComplexGeometry.LineBundle.Section.Ratio
public import ComplexGeometry.Manifold.Extension.LocalPowerRoot
public import ComplexGeometry.LineBundle.Morphism.Iso

/-!
# Local roots of a nonvanishing power frame
-/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.LineCocycle

section GlobalFrame

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {ι : Type*} (L : LineCocycle E X ι) {m : ℕ} (hm : 0 < m)
  (s : (L.power m).sections) {x : X} (hs : s.val x ≠ 0)

include hm hs in
/-- A nonzero value of a section of a positive power admits a holomorphic local frame root. -/
theorem exists_local_frame_power_root :
    ∃ (U : Opens X) (_ : x ∈ U) (t : L.sectionsOn U),
      ∀ y : U, t.val y ≠ 0 ∧ t.val y ^ m = s.val y := by
  let i := L.indexAt x
  let g := (L.power m).coeff s.val i
  have hi : x ∈ L.domain i := L.mem_domain x
  have hg : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g y := by
    filter_upwards [(L.domain i).isOpen.mem_nhds hi] with y hy
    exact ((s.property i) y hy).contMDiffAt ((L.domain i).isOpen.mem_nhds hy)
  have hgn : g x ≠ 0 := by
    apply ((L.power m).coeff_eq_zero_iff s.val (show x ∈ (L.power m).domain i from hi)).not.mpr
    exact hs
  obtain ⟨a,ha⟩ := exists_local_power_root hm hg hgn
  have hnear : ∀ᶠ y in 𝓝 x, (ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ a y ∧
      a y ≠ 0 ∧ a y ^ m = g y) ∧ y ∈ L.domain i :=
    ha.and ((L.domain i).isOpen.mem_nhds hi)
  obtain ⟨W,hW,hWo,hxW⟩ := mem_nhds_iff.mp hnear
  let U : Opens X := ⟨W,hWo⟩
  have hle : U ≤ L.domain i := fun _ hy ↦ (hW hy).2
  let b : HolomorphicFunction E U := ⟨fun y ↦ a y.val, by
    have hb : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ) ∞ a U := fun y hy ↦ ((hW hy).1.1).contMDiffWithinAt
    exact hb.comp_contMDiff contMDiff_subtypeVal (fun y ↦ y.property)⟩
  let t := (L.localCoeffEquiv hle).symm b
  refine ⟨U,hxW,t,?_⟩
  intro y
  have hcoef : L.factor (L.indexAt y.val) i y.val * t.val y = a y.val := by
    have h := congrArg (fun v : HolomorphicFunction E U ↦ v y)
      ((L.localCoeffEquiv hle).apply_symm_apply b)
    simpa [t,b,localCoeffEquiv_apply] using h
  have haroot := (hW y.property).1.2.2
  have hf : L.factor (L.indexAt y.val) i y.val ≠ 0 :=
    L.factor_ne_zero (L.mem_domain y.val) (hle y.property)
  have hp : L.factor (L.indexAt y.val) i y.val ^ m * t.val y ^ m =
      L.factor (L.indexAt y.val) i y.val ^ m * s.val y.val := by
    rw [← mul_pow,hcoef,haroot]
    simp [g,coeff,power,zpow_natCast]
  constructor
  · intro ht
    have hn := (hW y.property).1.2.1
    apply hn
    rw [← hcoef,ht,mul_zero]
  · exact mul_left_cancel₀ (pow_ne_zero _ hf) hp


end GlobalFrame

section OpenFrame

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {ι : Type*} (L : LineCocycle E X ι)
  {m : ℕ} (hm : 0 < m) (V : Opens X) (s : (L.power m).sectionsOn V)
  {x : V} (hs : s.val x ≠ 0)

include hm hs in
/-- A frame of a positive power has a local holomorphic root on any open base. -/
theorem exists_local_frame_power_root_on :
    ∃ (W : Opens V) (_ : x ∈ W) (t : (L.restrict V).sectionsOn W),
      ∀ y : W, t.val y ≠ 0 ∧ t.val y ^ m = s.val y.val := by
  let s' : ((L.restrict V).power m).sections := ⟨s.val, by
    simpa only [← pullback_power] using s.property⟩
  have hs' : s'.val x ≠ 0 := hs
  obtain ⟨W,hW,t,ht⟩ := (L.restrict V).exists_local_frame_power_root hm s' hs'
  exact ⟨W,hW,t,ht⟩

variable {κ : Type*} {K : LineCocycle E X κ}

include hm in
/-- A local frame of a line isomorphically identified with a power has local roots. -/
theorem exists_local_frame_root_of_power_iso (e : (L.power m).Iso K)
    (v : K.sectionsOn V) {x : V} (hv : v.val x ≠ 0) :
    ∃ (W : Opens V) (_ : x ∈ W) (t : (L.restrict V).sectionsOn W),
      ∀ y : W, t.val y ≠ 0 ∧ e.hom.val y.val.val * t.val y ^ m = v.val y.val := by
  let e' := e.pullback (contMDiff_subtypeVal (U := V))
  let s' : (L.power m).sectionsOn V := e'.symm.sectionsEquiv v
  have hs' : s'.val x ≠ 0 := by
    change (e'.symm.sectionsEquiv v).val x ≠ 0
    rw [Iso.sectionsEquiv_apply]
    exact mul_ne_zero (e'.symm.ne_zero x) hv
  obtain ⟨W,hW,t,ht⟩ := L.exists_local_frame_power_root_on hm V s' hs'
  refine ⟨W,hW,t,fun y ↦ ⟨(ht y).1,?_⟩⟩
  rw [(ht y).2]
  have he := congrArg (fun q : (K.restrict V).sections ↦ q.val y.val)
    (e'.sectionsEquiv.apply_symm_apply v)
  change e.hom.val y.val.val * s'.val y.val = v.val y.val at he
  exact he


end OpenFrame

end ComplexGeometry.LineCocycle
