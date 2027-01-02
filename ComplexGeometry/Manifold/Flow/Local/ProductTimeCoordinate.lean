module

import ComplexGeometry.Analysis.Cauchy.ParameterPrimitive
import ComplexGeometry.Manifold.Derivative.LocalInverse
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# A fiber coordinate with derivative one along a prescribed nonzero velocity
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]

theorem fderiv_first_axis {g : ℂ × D → ℂ} {p : ℂ × D} {c : ℂ}
    (hg : DifferentiableAt ℂ g p)
    (hd : HasDerivAt (fun z ↦ g (z,p.2)) c p.1) (v : ℂ) :
    fderiv ℂ g p (v,0) = v * c := by
  have he : fderiv ℂ g p (1,0) = c :=
    (hg.hasFDerivAt.comp_hasDerivAt p.1
      (hasFDerivAt_prodMk_left p.1 p.2 (𝕜 := ℂ)).hasDerivAt).unique hd
  rw [← he,← smul_eq_mul,← map_smul]
  simp

theorem exists_product_time_coordinate [FiniteDimensional ℂ D] {f : ℂ × D → ℂ} {p : ℂ × D}
    (hf : ∀ᶠ y in 𝓝 p, ContDiffAt ℂ ∞ f y) (hn : f p ≠ 0) :
    ∃ G : ℂ × D → ℂ × D, IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × D) 𝓘(ℂ,ℂ × D) ∞ G p ∧
      (∀ q, (G q).2 = q.2) ∧ ∀ᶠ y in 𝓝 p, fderiv ℂ G y (f y,0) = (1,0) := by
  have hn' := hf.self_of_nhds.continuousAt.eventually_ne hn
  have hi := eventually_discPrimitive (f := fun q ↦ (f q)⁻¹) (p := p)
    ((hf.and hn').mono fun _ hy ↦ hy.1.inv hy.2)
  let g := discPrimitive p.1 fun q ↦ (f q)⁻¹
  let G : ℂ × D → ℂ × D := fun q ↦ (g q,q.2)
  have hd : ∀ᶠ y in 𝓝 p, ContDiffAt ℂ ∞ G y ∧
      (∀ v : ℂ, fderiv ℂ G y (v,0) = (v * (f y)⁻¹,0)) ∧
      (∀ w, (fderiv ℂ G y w).2 = w.2) := by
    filter_upwards [hi] with y hy
    have hg : DifferentiableAt ℂ g y := hy.1.differentiableAt (by simp)
    have he : fderiv ℂ G y =
        (fderiv ℂ g y).prod (ContinuousLinearMap.snd ℂ ℂ D) :=
      (hg.hasFDerivAt.prodMk hasFDerivAt_snd).fderiv
    refine ⟨hy.1.prodMk contDiffAt_snd,fun v ↦ ?_,fun w ↦ by rw [he]; rfl⟩
    rw [he]
    exact Prod.ext (fderiv_first_axis hg hy.2 v) rfl
  refine ⟨G,isLocalDiffeomorphAt_of_bijective_fderiv (hd.mono fun _ hy ↦ hy.1) ?_,
    fun _ ↦ rfl,?_⟩
  · have hinj : Injective (fderiv ℂ G p) := by
      apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨v,w⟩ hw
      obtain ⟨_,h₁,h₂⟩ := hd.self_of_nhds
      have hw' : w = 0 := (h₂ _).symm.trans (congrArg Prod.snd hw)
      subst w
      rw [h₁ v] at hw
      simp [hn] at hw
      simp [hw]
    exact ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩
  · filter_upwards [hd,hn'] with y hy hn
    rw [hy.2.1,mul_inv_cancel₀ hn]

end ComplexGeometry
