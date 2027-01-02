module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Topology.Algebra.Module.ModuleTopology
public import ComplexGeometry.Manifold.Submersion.SubmersionChart

/-!
# Local factorization through the second coordinate
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

open Metric

theorem eventually_eq_snd_of_vertical_deriv {f : ℂ × ℂ → ℂ} {x : ℂ × ℂ}
    (h : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z ∧ ∀ v : ℂ, fderiv ℂ f z (v,0) = 0) :
    ∀ᶠ z in 𝓝 x, f z = f (x.1,z.2) := by
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [prod_mem_nhds (ball_mem_nhds x.1 hr) hV] with z hz
  let l := fun v : ℂ ↦ (v,z.2)
  have hl (v : ℂ) : HasFDerivAt l (ContinuousLinearMap.inl ℂ ℂ ℂ) v :=
    (hasFDerivAt_id (𝕜 := ℂ) v).prodMk (hasFDerivAt_const z.2 v)
  have he (v : ℂ) (hv : v ∈ ball x.1 r) :
      HasFDerivAt (f ∘ l) (0 : ℂ →L[ℂ] ℂ) v := by
    obtain ⟨hd,he⟩ := hUV (show (v,z.2) ∈ U ×ˢ V from ⟨hrU hv,hz.2⟩)
    have h₀ : (fderiv ℂ f (v,z.2)).comp (ContinuousLinearMap.inl ℂ ℂ ℂ) = 0 :=
      ContinuousLinearMap.ext fun w ↦ he w
    rw [← h₀]
    exact hd.hasFDerivAt.comp v (hl v)
  exact isOpen_ball.is_const_of_fderiv_eq_zero (f := f ∘ l)
    (convex_ball x.1 r).isPreconnected
    (fun v hv ↦ (he v hv).differentiableAt.differentiableWithinAt)
    (fun v hv ↦ (he v hv).fderiv) hz.1 (mem_ball_self hr)

end ComplexGeometry
