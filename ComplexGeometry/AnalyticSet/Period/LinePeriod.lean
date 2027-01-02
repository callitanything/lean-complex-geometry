module

import ComplexGeometry.Analysis.Hypersurface.Path.AnalyticTrace
import ComplexGeometry.Topology.Period.Extension.PeriodPullback
public import ComplexGeometry.AnalyticSet.Period.DiscPeriodTest
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Testing periods on a plane domain with isolated points removed
-/

public section

open Set Filter Function TopologicalSpace Metric
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

variable {R : Type*} [AddCommGroup R]

variable {X E I : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace I] [ChartedSpace I X] {C : ModelWithCorners ℂ E I}
  {L : FirstHomology X →+ R}

private theorem period_zero_of_factor {Y A : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    {y : Y} {a : A} (γ : Path y y) (δ : Path a a) (f : C(Y, X)) (g : C(A, Y))
    (he : ∀ t, g (δ t) = γ t)
    (h : ∀ b : A, ∀ k : FundamentalGroup A b,
      L (hurewicz ((f.comp g) b) (FundamentalGroup.map (f.comp g) b k)).toAdd = 0) :
    L (hurewicz (f y) (.of (.mk (γ.map f.continuous)))).toAdd = 0 := by
  have hy : g a = y := by simpa using he 0
  subst y
  have hp : γ = δ.map g.continuous := Path.ext (funext fun t ↦ (he t).symm)
  rw [hp]
  exact h a (.of (.mk δ))

/-- Test only affine rescalings centered at a missing point of the line. -/
@[expose] def ZeroOnRescaledDiscs {V : Opens ℂ} {U : Opens V} (f : C(U, X))
    (L : FirstHomology X →+ R) : Prop :=
  ∀ x : V, x ∉ U → ∀ r : ℝ, 0 < r → ∀ j : C(UpperDisc.disc,U),
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ j → (∀ z, (j z).val.val = (r : ℂ) * z.val + x.val) →
    ∀ b, ∀ a : FundamentalGroup UpperDisc.disc b,
      L (hurewicz ((f.comp j) b) (FundamentalGroup.map (f.comp j) b a)).toAdd = 0

theorem ZeroOnPuncturedDiscs.rescaled (hd : ZeroOnPuncturedDiscs C L)
    {V : Opens ℂ} {U : Opens V} (f : C(U,X)) (hf : ContMDiff 𝓘(ℂ) C ∞ f) :
    ZeroOnRescaledDiscs f L :=
  fun _ _ _ _ _ hj _ ↦ hd _ (hf.comp hj)

/-- Rescale a loop enclosing an isolated deleted point. The coordinate
on the domain and its inverse on the loop are given explicitly. -/
theorem ZeroOnRescaledDiscs.zero_near_isolated
    {V : Opens ℂ} {U : Opens V} (f : C(U, X)) (hd : ZeroOnRescaledDiscs f L)
    (x : V) (hx : x ∉ U) (hi : ∀ᶠ z in 𝓝[≠] x.val, ∃ t : V, t.val = z ∧ t ∈ U) :
    ∃ W ∈ 𝓝 x, ∀ y : U, ∀ γ : Path y y, (∀ t, (γ t).val ∈ W) →
      L (hurewicz (f y) (.of (.mk (γ.map f.continuous)))).toAdd = 0 := by
  obtain ⟨A, ha, hh⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hi
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp ha
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let k : UpperDisc.disc → ℂ := fun z ↦ (r : ℂ) * z.val + x.val
  have hm (z : UpperDisc.disc) : ∃ t : U, t.val.val = k z := by
    have h₁ : k z ∈ ball x.val r := by
      rw [mem_ball, dist_eq_norm]
      dsimp [k]
      rw [add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_lt_of_lt_one_right hr z.property.2
    have h₂ : k z ≠ x.val := by
      intro he
      exact mul_ne_zero hr0 z.property.1 (add_right_cancel (he.trans (zero_add _).symm))
    obtain ⟨t, ht, ht'⟩ := hh ⟨hb h₁, h₂⟩
    exact ⟨⟨t, ht'⟩, ht⟩
  choose g hg using hm
  have hgm : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ g := by
    apply (ContMDiff.subtypeVal_comp_iff U _).mp
    apply (ContMDiff.subtypeVal_comp_iff V _).mp
    rw [show (Subtype.val ∘ Subtype.val ∘ g) = k from funext hg]
    exact (show ContDiff ℂ ∞ (fun z : ℂ ↦ (r : ℂ) * z + x.val) from
      (contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.comp contMDiff_subtypeVal
  let j : C(UpperDisc.disc, U) := ⟨g, hgm.continuous⟩
  let W := (Subtype.val : V → ℂ) ⁻¹' ball x.val r
  let b (z : U) := (z.val.val - x.val) / (r : ℂ)
  have hc : Continuous b := ((continuous_subtypeVal.comp
    continuous_subtypeVal).sub continuous_const).div_const _
  have hmem (z : U) (hz : z.val ∈ W) : b z ∈ UpperDisc.disc := by
    constructor
    · exact div_ne_zero (sub_ne_zero.mpr (fun h ↦ hx ((Subtype.ext h : z.val = x) ▸
        z.property))) hr0
    · dsimp only [b]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
        div_lt_one hr, ← dist_eq_norm]
      exact hz
  refine ⟨W, continuous_subtypeVal.continuousAt.preimage_mem_nhds
    (ball_mem_nhds _ hr), fun y γ hγ ↦ ?_⟩
  let d : UpperDisc.disc := ⟨b y, hmem y (γ.source ▸ hγ 0)⟩
  let δ : Path d d :=
    { toFun := fun t ↦ ⟨b (γ t), hmem _ (hγ t)⟩
      continuous_toFun := (hc.comp γ.continuous).subtype_mk _
      source' := Subtype.ext (congrArg b γ.source)
      target' := Subtype.ext (congrArg b γ.target) }
  apply period_zero_of_factor γ δ f j _ (hd x hx r hr j hgm hg)
  intro t
  apply Subtype.ext
  apply Subtype.ext
  change (g (δ t)).val.val = _
  rw [hg]
  change (r : ℂ) * ((↑(γ t).val - x.val) / r) + x.val = _
  rw [mul_div_cancel₀ _ hr0, sub_add_cancel]

theorem ZeroOnRescaledDiscs.zero_on_line
    (hp : HasPeriodPotential L) {V : Opens ℂ} (hc : Convex ℝ (V : Set ℂ))
    {U : Opens V} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {g : ℂ → F} (hg : AnalyticOnNhd ℂ g (V : Set ℂ))
    (hu : ∀ z : V, z ∈ U ↔ g z.val ≠ 0)
    (f : C(U, X)) (hd : ZeroOnRescaledDiscs f L)
    (y : U) (a : FundamentalGroup U y) :
    L (hurewicz (f y) (FundamentalGroup.map f y a)).toAdd = 0 := by
  have hy := (hu y.val).mp y.property
  have hn : ∃ z ∈ (V : Set ℂ), g z ≠ 0 := ⟨y.val.val, y.val.property, hy⟩
  have hv := hc.isConnected ⟨y.val.val, y.val.property⟩
  have : ContractibleSpace V := hc.contractibleSpace hv.nonempty
  have : LocallyPathConnectedSpace V := V.isOpen.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace U := U.isOpen.locallyPathConnectedSpace
  have ht : HasConnectedTrace (U : Set V) := by
    rw [show (U : Set V) = {z : V | g z.val ≠ 0} from Set.ext hu]
    exact hasConnectedTrace_ne_zero_of_analytic_line V.isOpen hv hg hn
  refine hp.zero_on_trace U.isOpen ht f (fun x hx ↦ hd.zero_near_isolated f x hx ?_) y a
  have hi : ∀ᶠ z in 𝓝[≠] x.val, g z ≠ 0 := by
    by_contra! he
    exact hy (hg.eqOn_zero_of_preconnected_of_frequently_eq_zero hc.isPreconnected
      x.property he y.val.property)
  filter_upwards [hi, mem_nhdsWithin_of_mem_nhds (V.isOpen.mem_nhds x.property)] with z hz hz'
  exact ⟨⟨z, hz'⟩, rfl, (hu _).mpr hz⟩

theorem ZeroOnPuncturedDiscs.zero_near_isolated (hd : ZeroOnPuncturedDiscs C L)
    {V : Opens ℂ} {U : Opens V} (f : C(U, X)) (hf : ContMDiff 𝓘(ℂ, ℂ) C ∞ f)
    (x : V) (hx : x ∉ U) (hi : ∀ᶠ z in 𝓝[≠] x.val, ∃ t : V, t.val = z ∧ t ∈ U) :
    ∃ W ∈ 𝓝 x, ∀ y : U, ∀ γ : Path y y, (∀ t, (γ t).val ∈ W) →
      L (hurewicz (f y) (.of (.mk (γ.map f.continuous)))).toAdd = 0 :=
  (hd.rescaled f hf).zero_near_isolated f x hx hi

theorem ZeroOnPuncturedDiscs.zero_on_line (hd : ZeroOnPuncturedDiscs C L)
    (hp : HasPeriodPotential L) {V : Opens ℂ} (hc : Convex ℝ (V : Set ℂ))
    {U : Opens V} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {g : ℂ → F} (hg : AnalyticOnNhd ℂ g (V : Set ℂ))
    (hu : ∀ z : V, z ∈ U ↔ g z.val ≠ 0)
    (f : C(U, X)) (hf : ContMDiff 𝓘(ℂ, ℂ) C ∞ f)
    (y : U) (a : FundamentalGroup U y) :
    L (hurewicz (f y) (FundamentalGroup.map f y a)).toAdd = 0 :=
  (hd.rescaled f hf).zero_on_line hp hc hg hu f y a

end ComplexGeometry
