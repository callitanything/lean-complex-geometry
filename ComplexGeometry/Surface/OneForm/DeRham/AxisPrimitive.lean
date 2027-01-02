module

import ComplexGeometry.Manifold.Flow.Local.ProductTimeCoordinate
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import ComplexGeometry.Analysis.Cauchy.ParameterPrimitive

/-!
# Holomorphic primitives in a prescribed direction
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped ContDiff Topology

namespace ComplexGeometry

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


theorem exists_axis_primitive [FiniteDimensional ℂ E]
    {f : E → ℂ} {a v : E} (hf : ∀ᶠ x in 𝓝 a, ContDiffAt ℂ ∞ f x)
    (l : E →L[ℂ] ℂ) (hl : l v = 1) :
    ∃ g : E → ℂ, ∀ᶠ x in 𝓝 a, ContDiffAt ℂ ∞ g x ∧ fderiv ℂ g x v = f x := by
  let p := l.prod (ContinuousLinearMap.id ℂ E - l.smulRight v)
  let s : ℂ × E → E := fun y ↦ y.2 + y.1 • v
  have hsp (x : E) : s (p x) = x := sub_add_cancel x _
  have hv : p v = (1,0) := by simp [p,hl]
  have hs : ContDiff ℂ ∞ s := contDiff_snd.add (contDiff_fst.smul contDiff_const)
  have hj : ∀ᶠ y in 𝓝 (p a), ContDiffAt ℂ ∞ (f ∘ s) y := by
    have he : Tendsto s (𝓝 (p a)) (𝓝 a) := by
      simpa only [hsp] using (hs.continuous.tendsto (p a))
    exact (he.eventually hf).mono fun y hy ↦ hy.comp y hs.contDiffAt
  let G := discPrimitive (p a).1 (f ∘ s)
  refine ⟨G ∘ p, ?_⟩
  filter_upwards [(p.continuous.continuousAt (x := a)).tendsto.eventually
    (eventually_discPrimitive hj)] with x hx
  have hG : DifferentiableAt ℂ G (p x) := hx.1.differentiableAt (by simp)
  refine ⟨hx.1.comp x p.contDiff.contDiffAt,?_⟩
  rw [fderiv_comp _ hG p.differentiableAt, p.fderiv, ContinuousLinearMap.comp_apply, hv]
  have he := fderiv_first_axis hG hx.2 1
  simpa only [one_mul,Function.comp_apply,hsp] using he

end ComplexGeometry
