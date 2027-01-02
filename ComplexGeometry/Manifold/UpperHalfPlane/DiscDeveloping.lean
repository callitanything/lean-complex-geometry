module

import ComplexGeometry.Fibration.PuncturedDisc.PuncturedDiscLift
import ComplexGeometry.Analysis.HalfPlane.HalfPlaneTranslation
public import Mathlib.Topology.Covering.Quotient
public import ComplexGeometry.Analysis.HalfPlane.UpperDisc
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Topology.Homotopy.Lifting

/-!
# A developing map on a discrete cover has no dilation on punctured discs
-/

public section

open Function Filter
open scoped Topology Manifold ContDiff

namespace ComplexGeometry.UpperDisc

variable {T X E I G : Type*} [TopologicalSpace T] [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace I] [ChartedSpace I X]
  {C : ModelWithCorners ℂ E I} [Group G] [MulAction G T] {p : T → X}

theorem lift_constant_log_height (hp : IsQuotientCoveringMap p G)
    (w : T → ℂ) (hpos : ∀ t, 0 < (w t).im)
    (ha : ∀ g : G, ∃ a b : ℝ, 0 < a ∧ ∀ t, w (g • t) = a * w t + b)
    (hl : ∀ t, ∃ v : X → ℂ, ContMDiffAt C 𝓘(ℂ, ℂ) ∞ v (p t) ∧
      ∀ᶠ y in 𝓝 t, w y = v (p y))
    {f : disc → X} (hf : ContMDiff 𝓘(ℂ, ℂ) C ∞ f) :
    ∃ F : upper → T, Continuous F ∧ p ∘ F = f ∘ proj ∧
      ∀ x y, proj x = proj y → Real.log (w (F x)).im = Real.log (w (F y)).im := by
  classical
  let x₀ : upper := ⟨Complex.I, by simp [upper]⟩
  obtain ⟨t₀, ht₀⟩ := hp.surjective (f (proj x₀))
  obtain ⟨F, ⟨hF₀, hF⟩, _⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨f ∘ proj, hf.continuous.comp covering.continuous⟩ x₀ t₀ ht₀
  let τ : upper → upper := fun z ↦ ⟨z.val + 1, by simpa [upper] using z.property⟩
  have hτ : Continuous τ := (continuous_subtypeVal.add continuous_const).subtype_mk _
  have hproj (z : upper) : proj (τ z) = proj z := by
    apply Subtype.ext
    exact q_add_one z.val
  have hsame : p (F (τ x₀)) = p (F x₀) := by
    exact (congrFun hF (τ x₀)).trans ((congrArg f (hproj x₀)).trans (congrFun hF x₀).symm)
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (hp.apply_eq_iff_mem_orbit.mp hsame)
  have hdeck : (fun z : upper ↦ F (τ z)) = fun z ↦ g • F z := by
    apply hp.isCoveringMap.eq_of_comp_eq (F.continuous.comp hτ)
      ((hp.toContinuousConstSMul.continuous_const_smul g).comp F.continuous) ?_ x₀ hg.symm
    funext z
    change p (F (τ z)) = p (g • F z)
    rw [hp.map_smul]
    exact (congrFun hF (τ z)).trans ((congrArg f (hproj z)).trans (congrFun hF z).symm)
  obtain ⟨a, b, ha0, hab⟩ := ha g
  let e : ℂ → upper := invFun (Subtype.val : upper → ℂ)
  have he (z : upper) : e z.val = z := leftInverse_invFun Subtype.val_injective z
  let W : ℂ → ℂ := fun z ↦ w (F (e z))
  have hW (z : ℂ) (hz : 0 < z.im) : DifferentiableAt ℂ W z := by
    have hemd : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ e z := by
      apply (ContMDiffAt.subtypeVal_comp_iff upper e z).mp
      apply contMDiffAt_id.congr_of_eventuallyEq
      filter_upwards [upper.isOpen.mem_nhds (show z ∈ upper from hz)] with t ht
      exact invFun_eq ⟨⟨t, ht⟩, rfl⟩
    have hecont : ContinuousAt e z := hemd.continuousAt
    obtain ⟨v, hv, hvl⟩ := hl (F (e z))
    have hFcont : ContinuousAt (fun t ↦ F (e t)) z := F.continuous.continuousAt.comp hecont
    have hpF : p (F (e z)) = f (proj (e z)) := congrFun hF (e z)
    have hlocal : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞
        (fun t ↦ v (f (proj (e t)))) z := by
      have hfe := (hf.comp holomorphic_proj).contMDiffAt.comp z hemd
      exact (hpF ▸ hv).comp z hfe
    have hWmd : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ W z := by
      apply hlocal.congr_of_eventuallyEq
      filter_upwards [hFcont hvl] with t ht
      change w (F (e t)) = v (f (proj (e t)))
      rw [ht]
      exact congrArg v (congrFun hF (e t))
    exact (hWmd.mdifferentiableAt (by simp)).differentiableAt
  have hWpos (z : ℂ) (hz : 0 < z.im) : 0 < (W z).im := hpos _
  have hWtrans (z : ℂ) (hz : 0 < z.im) : W (z + 1) = a * W z + b := by
    let z' : upper := ⟨z, hz⟩
    have hz' : e z = z' := he z'
    have hz1 : e (z + 1) = τ z' := he (τ z')
    change w (F (e (z + 1))) = a * w (F (e z)) + b
    rw [hz1, hz', congrFun hdeck, hab]
  have ha1 := multiplier_eq_one_of_translation hW hWpos ha0 hWtrans
  refine ⟨F, F.continuous, hF, ?_⟩
  intro x y hxy
  let V : ℂ → ℝ := fun z ↦ Real.log (W z).im
  have hv (z : ℂ) (hz : 0 < z.im) : V (z + 1) = V z := by
    dsimp [V]
    rw [hWtrans z hz, ha1]
    simp
  have hh := eq_of_unit_period hv x y hxy
  simpa [V, W, he] using hh

end ComplexGeometry.UpperDisc
