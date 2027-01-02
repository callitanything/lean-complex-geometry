module

public import ComplexGeometry.Surface.EllipticBundle.Coordinates
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Constancy of the linear part in a continuous family of elliptic maps
-/

public section

open Function Filter Set
open scoped Topology

namespace ComplexGeometry

private theorem slope_unique (F : Submodule ℤ ℂ) [DiscreteTopology F]
    (α β b : ℂ)
    (h : ∀ w, translationProjection F (α * w + b) =
      translationProjection F (β * w + b)) : α = β := by
  have hm (w : ℂ) : (α - β) * w ∈ F := by
    have hh := (translationProjection_eq_iff F).mp (h w)
    convert hh using 1; ring
  let t : ℂ → F := fun w => ⟨(α - β) * w, hm w⟩
  have ht : Continuous t := by
    apply Continuous.subtype_mk
    fun_prop
  have he := congrArg Subtype.val (ht.isConst_of_preconnectedSpace 1 0)
  simp [t] at he
  exact sub_eq_zero.mp he

theorem eventually_elliptic_slope (F : Submodule ℤ ℂ) [DiscreteTopology F]
    {D : Type*} [TopologicalSpace D] {x : D} {f : D → ℂ → EllipticQuotient F}
    (hf : ∀ w, ContinuousAt (fun z ↦ f z w) x) {a : D → ℂ} (ha : ContinuousAt a x)
    {n : ℕ} [NeZero n]
    (h : ∀ᶠ z in 𝓝 x, ∃ c : rootsOfUnity n ℂ, ∀ w,
      f z w = translationProjection F ((c.val : ℂ) * w + a z)) :
    ∃ c : rootsOfUnity n ℂ, ∀ᶠ z in 𝓝 x, ∀ w,
      f z w = translationProjection F ((c.val : ℂ) * w + a z) := by
  obtain ⟨c₀, hc₀⟩ := mem_of_mem_nhds h
  refine ⟨c₀, ?_⟩
  have exclude (c : rootsOfUnity n ℂ) (hne : c ≠ c₀) :
      ∀ᶠ z in 𝓝 x, ¬ ∀ w, f z w =
        translationProjection F ((c.val : ℂ) * w + a z) := by
    have hx : ¬ ∀ w, f x w =
        translationProjection F ((c.val : ℂ) * w + a x) := by
      intro hc
      have hα := slope_unique F (c.val : ℂ) (c₀.val : ℂ) (a x)
        (fun w => (hc w).symm.trans (hc₀ w))
      apply hne
      apply Subtype.ext
      apply Units.ext
      exact hα
    obtain ⟨w, hw⟩ := not_forall.mp hx
    have hcont : ContinuousAt (fun z =>
        translationProjection F ((c.val : ℂ) * w + a z)) x :=
      (isCoveringMap_translationProjection F).continuous.continuousAt.comp
        (continuousAt_const.add ha)
    have hne' := ((hf w).ne_iff_eventually_ne hcont).1 hw
    exact hne'.mono (fun z hz hzall => hz (hzall w))
  have hall : ∀ᶠ z in 𝓝 x, ∀ c : rootsOfUnity n ℂ, c ≠ c₀ →
      ¬ ∀ w, f z w = translationProjection F ((c.val : ℂ) * w + a z) := by
    apply Filter.eventually_all.mpr
    intro c
    by_cases hc : c = c₀
    · exact Filter.Eventually.of_forall (by simp [hc])
    · exact (exclude c hc).mono (fun _ hz _ => hz)
  filter_upwards [h, hall] with z ⟨c, hc⟩ hn
  have heq : c = c₀ := by
    by_contra hne
    exact hn c hne hc
  simpa [heq] using hc

end ComplexGeometry
