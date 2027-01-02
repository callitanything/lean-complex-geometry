module

public import ANNS.ChapterIII.SmoothFunctionAction
import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Action
public import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Sheaf

/-!
# Extension by zero and cutoffs

A form on an open set `V` that vanishes near every point of `U` outside `V` extends by
zero to `U`. Let `ρ` be a smooth function and let `w` be a closed form on the
intersection of `U₀` and `U₁`. If `ρ` vanishes near the points of `U₁` outside `U₀` and
is one near the points of `U₀` outside `U₁`, then `(1 - ρ) w` and `-ρ w` extend to `U₀`
and `U₁`. Their images under `∂̄` agree and give a form on the whole space.
-/

@[expose] public noncomputable section

open TopologicalSpace Set Filter
open scoped ContDiff Manifold Bundle Topology
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation

namespace ComplexGeometry.ANNSComparison.FormSheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  [TopologicalSpace (Bundle.TotalSpace (ComplexTangent.H r) W)]
variable {P : Presentation A W r} {U V : Opens X} {p q : ℕ}

open scoped Classical in
/-- The values of a form, and zero outside its domain. -/
def zeroValues (v : P.Form V p q) : P.Values := fun a x i ↦
  if x ∈ V then Form.point v a x i else 0

/-- The form `v` vanishes near every point of `U` outside `V`. -/
def VanishesOutside (U : Opens X) (v : P.Form V p q) : Prop :=
  ∀ x ∈ U, x ∉ V → ∀ᶠ y in 𝓝 x, y ∈ V → ∀ (a : P.Display), y ∈ a.base → ∀ i, Form.point v a y i = 0

theorem smooth_zeroValues (v : P.Form V p q) (h : VanishesOutside U v) :
    P.SmoothValues U p q (zeroValues v) where
  degree a x hx _ i := by
    by_cases hv : x ∈ V
    · rw [zeroValues,ite_eq_left hv]
      exact Form.point_degree v a hx hv i
    · rw [zeroValues,ite_eq_right hv]
      simp [Bidegree.ofType]
  transform a b x ha hb _ i := by
    by_cases hv : x ∈ V
    · simp only [zeroValues,ite_eq_left hv]
      exact Form.point_change v a b ha hb hv i
    · simp only [zeroValues,ite_eq_right hv,map_zero,smul_zero,Finset.sum_const_zero]
  smooth a i z hz hu := by
    by_cases hv : a.e.symm z ∈ V
    · have ht : z ∈ (a.cut V).domain := ⟨hz.1,hz.2,hv⟩
      refine ⟨(a.cut V).domain,v.val ⟨a.cut V,a.cut_in V⟩ i,ht,?_⟩
      filter_upwards [(a.cut V).domain.isOpen.eventually_mem ht] with y hy
      have hy' : a.e.symm y ∈ V := ((a.cut V).from_domain hy).2
      exact (ite_eq_left hy').trans (Form.point_column v a i hy)
    · refine ⟨a.domain,0,hz,?_⟩
      have hc : Tendsto a.e.symm (𝓝 z) (𝓝 (a.e.symm z)) := a.e.continuousAt_symm hz.1
      filter_upwards [hc.eventually (h _ hu hv),a.domain.isOpen.eventually_mem hz] with y hy ha
      rw [map_zero,zeroValues]
      split_ifs with hyV
      · exact hy hyV a (a.from_domain ha) i
      · rfl

/-- Extension of a form by zero. -/
def extendZero (v : P.Form V p q) (h : VanishesOutside U v) : P.Form U p q :=
  (smooth_zeroValues v h).assemble.choose

theorem point_extendZero (v : P.Form V p q) (h : VanishesOutside U v) (a : P.Display) {x : X}
    (hx : x ∈ a.base) (hu : x ∈ U) (hv : x ∈ V) (i : Fin r) :
    Form.point (extendZero v h) a x i = Form.point v a x i :=
  ((smooth_zeroValues v h).assemble.choose_spec.1 a x hx hu i).trans (ite_eq_left hv)

theorem point_extendZero_of_notMem (v : P.Form V p q) (h : VanishesOutside U v) (a : P.Display)
    {x : X} (hx : x ∈ a.base) (hu : x ∈ U) (hv : x ∉ V) (i : Fin r) :
    Form.point (extendZero v h) a x i = 0 :=
  ((smooth_zeroValues v h).assemble.choose_spec.1 a x hx hu i).trans (ite_eq_right hv)

/-- On an open subset of `V` the extension has the same restriction. -/
theorem restrict_extendZero (v : P.Form V p q) (h : VanishesOutside U v) (T : Opens X)
    (hT : T ≤ U) (hV : T ≤ V) :
    P.restrictForm p q hT (extendZero v h) = P.restrictForm p q hV v :=
  Form.point_ext fun a x hx ht i ↦ by
    rw [Form.point_restrict _ a hT hx ht,Form.point_restrict _ a hV hx ht,
      point_extendZero v h a hx (hT ht) (hV ht)]

/-- If a form vanishes on an open neighborhood of a point, so does its image under `∂̄`
at the point. -/
theorem point_dbar_eq_zero {v : P.Form U p q} (a : P.Display) {x : X} (hx : x ∈ a.base)
    {T : Opens X} (ht : x ∈ T) (hT : T ≤ U) (h : P.restrictForm p q hT v = 0) (i : Fin r) :
    Form.point (P.dbar U p q v) a x i = 0 := by
  rw [← Form.point_restrict (P.dbar U p q v) a hT hx ht]
  refine (congrArg (fun z ↦ Form.point (P.dbar T p q z) a x i) h).trans ?_
  rw [map_zero,Form.point_zero]

variable {U₀ U₁ : Opens X} (w : P.Form V p q) {ρ : X → ℂ}

/-- The multiple `f w` vanishes outside if `f` vanishes near the points outside. -/
theorem vanishesOutside_mul {f : X → ℂ} (hf : P.SmoothOn V f) (w : P.Form V p q)
    (h : ∀ x ∈ U, x ∉ V → ∀ᶠ y in 𝓝 x, f y = 0) : VanishesOutside U (hf.mul w) := fun x hx hv ↦ by
  filter_upwards [h x hx hv] with y hy hyV a ha i
  rw [point_mul hf w a ha hyV,hy,zero_smul]

/-- A form `w` with `∂̄w = 0` on an intersection is `c₀ - c₁`, where `c₀ = (1 - ρ) w` and
`c₁ = -ρ w` are extended by zero. Their images under `∂̄` give a form `τ` on the whole
space, which vanishes outside the intersection. -/
theorem exists_cutoff (hV : V = U₀ ⊓ U₁) (hU : U₀ ⊔ U₁ = ⊤) (hw : P.dbar V p q w = 0)
    (h₀ : ∀ x ∈ U₀, x ∉ V → ∀ᶠ y in 𝓝 x, ρ y = 1) (h₁ : ∀ x ∈ U₁, x ∉ V → ∀ᶠ y in 𝓝 x, ρ y = 0)
    (hρ : P.SmoothOn ⊤ ρ) :
    ∃ (c₀ : P.Form U₀ p q) (c₁ : P.Form U₁ p q) (τ : P.Form ⊤ p (q + 1)),
      P.dbar U₀ p q c₀ = P.restrictForm p (q + 1) le_top τ ∧
      P.dbar U₁ p q c₁ = P.restrictForm p (q + 1) le_top τ ∧
      P.restrictForm p q (hV.trans_le inf_le_right) c₁ -
        P.restrictForm p q (hV.trans_le inf_le_left) c₀ = -w ∧
      (∀ (a : P.Display) (x : X), x ∈ a.base → x ∈ V → ∀ i,
        Form.point c₀ a x i = (1 - ρ x) • Form.point w a x i) ∧
      (∀ (a : P.Display) (x : X), x ∈ a.base → x ∈ U₀ → x ∉ V → ∀ i, Form.point c₀ a x i = 0) ∧
      (∀ (a : P.Display) (x : X), x ∈ a.base → x ∈ V → ∀ i,
        Form.point c₁ a x i = (-ρ x) • Form.point w a x i) ∧
      ∀ (a : P.Display) (x : X), x ∈ a.base → x ∉ V → ∀ i, Form.point τ a x i = 0 := by
  have hV₀ : V ≤ U₀ := hV.trans_le inf_le_left
  have hV₁ : V ≤ U₁ := hV.trans_le inf_le_right
  have s₀ : P.SmoothOn V (fun x ↦ 1 - ρ x) := fun a ↦ contDiffOn_const.sub (hρ ⟨a.val,le_top⟩)
  have s₁ : P.SmoothOn V (fun x ↦ -ρ x) := fun a ↦ (hρ ⟨a.val,le_top⟩).neg
  have v₀ : VanishesOutside U₀ (s₀.mul w) := vanishesOutside_mul s₀ w fun x hx hv ↦
    (h₀ x hx hv).mono fun y hy ↦ by rw [hy,sub_self]
  have v₁ : VanishesOutside U₁ (s₁.mul w) := vanishesOutside_mul s₁ w fun x hx hv ↦
    (h₁ x hx hv).mono fun y hy ↦ by rw [hy,neg_zero]
  let c₀ := extendZero (s₀.mul w) v₀
  let c₁ := extendZero (s₁.mul w) v₁
  have e₀ (a : P.Display) {x : X} (hx : x ∈ a.base) (hv : x ∈ V) (i : Fin r) :
      Form.point c₀ a x i = (1 - ρ x) • Form.point w a x i :=
    (point_extendZero _ v₀ a hx (hV₀ hv) hv i).trans (point_mul s₀ w a hx hv i)
  have e₁ (a : P.Display) {x : X} (hx : x ∈ a.base) (hv : x ∈ V) (i : Fin r) :
      Form.point c₁ a x i = (-ρ x) • Form.point w a x i :=
    (point_extendZero _ v₁ a hx (hV₁ hv) hv i).trans (point_mul s₁ w a hx hv i)
  have hd : P.restrictForm p q hV₁ c₁ - P.restrictForm p q hV₀ c₀ = -w := by
    rw [sub_eq_iff_eq_add]
    refine Form.point_ext fun a x hx hv i ↦ ?_
    rw [Form.point_restrict _ a hV₁ hx hv,e₁ a hx hv,Form.point_add,
      Form.point_restrict _ a hV₀ hx hv,e₀ a hx hv,show -w = (-1 : ℂ) • w from (neg_one_smul ℂ w).symm,
      Form.point_smul,← add_smul]
    congr 1
    ring
  -- the two derivatives agree on the intersection
  have hdd : P.restrictForm p (q + 1) hV₁ (P.dbar U₁ p q c₁) =
      P.restrictForm p (q + 1) hV₀ (P.dbar U₀ p q c₀) := by
    have h := congrArg (P.dbar V p q) hd
    rw [map_sub,map_neg,hw,neg_zero,sub_eq_zero] at h
    exact h
  -- near a point of `U₀` outside `U₁` the form `c₀` is zero
  have z₀ (x : X) (hx : x ∈ U₀) (hv : x ∉ V) : ∃ T : Opens X, x ∈ T ∧ ∃ hT : T ≤ U₀,
      P.restrictForm p q hT c₀ = 0 := by
    obtain ⟨T,hT,ho,hxT⟩ := eventually_nhds_iff.mp (h₀ x hx hv)
    refine ⟨⟨T,ho⟩ ⊓ U₀,⟨hxT,hx⟩,inf_le_right,Form.point_ext fun a y hy ht i ↦ ?_⟩
    rw [Form.point_restrict _ a inf_le_right hy ht,Form.point_zero]
    by_cases hyV : y ∈ V
    · rw [e₀ a hy hyV,hT y ht.1,sub_self,zero_smul]
    · exact point_extendZero_of_notMem _ v₀ a hy ht.2 hyV i
  have d₀ (a : P.Display) {x : X} (ha : x ∈ a.base) (hx : x ∈ U₀) (hv : x ∉ V) (i : Fin r) :
      Form.point (P.dbar U₀ p q c₀) a x i = 0 := by
    obtain ⟨T,hxT,hT,hz⟩ := z₀ x hx hv
    exact point_dbar_eq_zero a ha hxT hT hz i
  have hmem {x : X} (hx : x ∉ U₁) : x ∈ U₀ ∧ x ∉ V := by
    refine ⟨?_,fun h ↦ hx (hV₁ h)⟩
    have h : x ∈ U₀ ⊔ U₁ := hU ▸ trivial
    exact h.resolve_right hx
  have d₁ (a : P.Display) {x : X} (ha : x ∈ a.base) (hv : x ∈ V) (i : Fin r) :
      Form.point (P.dbar U₁ p q c₁) a x i = Form.point (P.dbar U₀ p q c₀) a x i := by
    rw [← Form.point_restrict (P.dbar U₁ p q c₁) a hV₁ ha hv,hdd,
      Form.point_restrict (P.dbar U₀ p q c₀) a hV₀ ha hv]
  have vt : VanishesOutside ⊤ (P.dbar U₁ p q c₁) := fun x _ hx ↦ by
    obtain ⟨hx₀,hv⟩ := hmem hx
    obtain ⟨T,hxT,hT,hz⟩ := z₀ x hx₀ hv
    filter_upwards [T.isOpen.eventually_mem hxT] with y hy hy₁ a ha i
    have hyV : y ∈ V := hV ▸ ⟨hT hy,hy₁⟩
    rw [d₁ a ha hyV]
    exact point_dbar_eq_zero a ha hy hT hz i
  refine ⟨c₀,c₁,extendZero (P.dbar U₁ p q c₁) vt,?_,?_,hd,fun a x hx hv i ↦ e₀ a hx hv i,
    fun a x hx hu hv i ↦ point_extendZero_of_notMem _ v₀ a hx hu hv i,
    fun a x hx hv i ↦ e₁ a hx hv i,fun a x hx hu i ↦ ?_⟩
  · refine Form.point_ext fun a x hx hu i ↦ ?_
    rw [Form.point_restrict _ a le_top hx hu]
    by_cases hv : x ∈ V
    · rw [point_extendZero _ vt a hx trivial (hV₁ hv),d₁ a hx hv]
    · have hu₁ : x ∉ U₁ := fun h ↦ hv (hV ▸ ⟨hu,h⟩)
      rw [d₀ a hx hu hv,point_extendZero_of_notMem _ vt a hx trivial hu₁]
  · exact (restrict_extendZero _ vt U₁ le_top le_rfl).symm
  · by_cases hx₁ : x ∈ U₁
    swap
    · exact point_extendZero_of_notMem _ vt a hx trivial hx₁ i
    have hv := hu
    obtain ⟨T,hT,ho,hxT⟩ := eventually_nhds_iff.mp (h₁ x hx₁ hv)
    let T' : Opens X := ⟨T,ho⟩ ⊓ U₁
    have hz : P.restrictForm p q (inf_le_right : T' ≤ U₁) c₁ = 0 :=
      Form.point_ext fun a y hy ht i ↦ by
        rw [Form.point_restrict _ a inf_le_right hy ht,Form.point_zero]
        by_cases hyV : y ∈ V
        · rw [e₁ a hy hyV,hT y ht.1,neg_zero,zero_smul]
        · exact point_extendZero_of_notMem _ v₁ a hy ht.2 hyV i
    rw [point_extendZero _ vt a hx trivial hx₁]
    exact point_dbar_eq_zero a hx (T := T') ⟨hxT,hx₁⟩ inf_le_right hz i

end ComplexGeometry.ANNSComparison.FormSheaf
