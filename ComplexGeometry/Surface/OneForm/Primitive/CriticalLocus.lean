module

import ComplexGeometry.Manifold.OneForm.Period.OpenPrimitive
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# A local potential is constant on the critical locus near each critical point
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

open IsManifold TopologicalSpace
variable {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {x : X} {f g : X → ℂ}

theorem constant_on_critical_near
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f y) :
    ∀ᶠ y in 𝓝 x, mvfderiv 𝓘(ℂ,E) f y = 0 → f y = f x := by
  obtain ⟨S,hS,ho,hx⟩ := mem_nhds_iff.mp hf
  let U : Opens X := ⟨S,ho⟩
  have hu : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y : U ↦ f y.val) :=
    fun y ↦ (contMDiffAt_subtype_iff (x := y)).mpr (hS y.property)
  have he := eventually_eq_of_critical_curve hu (⟨x,hx⟩ : U)
  rw [← U.isOpenEmbedding'.map_nhds_eq (⟨x,hx⟩ : U)]
  apply eventually_map.mpr
  filter_upwards [he] with y hy
  intro h
  apply hy
  rintro hsur
  obtain ⟨v,hv⟩ := hsur (1 : ℂ)
  let w : E := v
  have h0 := modelDifferential_scalar_restrict (x := y) (f := f) (hS y.property) w
  rw [h] at h0
  exact zero_ne_one (h0.symm.trans hv)

theorem eventuallyEq_of_mvfderiv_eq
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f y)
    (hg : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g y)
    (hd : ∀ᶠ y in 𝓝 x, mvfderiv 𝓘(ℂ,E) f y = mvfderiv 𝓘(ℂ,E) g y) :
    (fun y ↦ f y - f x) =ᶠ[𝓝 x] fun y ↦ g y - g x := by
  have hfg : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (f - g) y := by
    filter_upwards [hf,hg] with y hy hz using hy.sub hz
  filter_upwards [hf,hg,hd,constant_on_critical_near hfg] with y hfy hgy hdy h
  have e : mvfderiv 𝓘(ℂ,E) (f - g) y = 0 := by
    rw [mvfderiv_sub (hfy.mdifferentiableAt (by simp)) (hgy.mdifferentiableAt (by simp)),
      hdy,sub_self]
  have he := h e
  simp only [Pi.sub_apply] at he
  linear_combination he

end ComplexGeometry.SurfaceIndex
