module

public import ComplexGeometry.Analysis.MeanValue.LatticeCorrection
public import ComplexGeometry.Surface.EllipticBundle.FiberOrigin
public import ComplexGeometry.Manifold.Translation.FiberShift

/-!
# Global holomorphic coordinates from local fiber origins
-/

public section

open Function Filter
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

open EllipticCoordinates

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]
  {P : ℂ × ℂ → Y} {j : E ≃L[ℂ] ℂ × ℂ}

theorem IsFiberOrigin.shift {z u : ℂ} {b c : ℂ → ℂ}
    (h : IsFiberOrigin P j z b) (hc : Differentiable ℂ c)
    (hp : ∀ v w : ℂ, P (v + u, w + c v) = P (v, w)) :
    IsFiberOrigin P j (z - u) (fun w ↦ b (w + u)) := by
  refine ⟨h.1.comp_of_eq (continuousAt_id.add_const u) (sub_add_cancel _ _), fun x hx ↦ ?_⟩
  let g := fun y : E ↦ j.symm ((j y).1 + u, (j y).2 + c (j y).1)
  have hg : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ g x :=
    isLocalDiffeomorphAt_fiber_shift j u x (Eventually.of_forall hc)
  have he : (P ∘ (shear j b).symm) ∘ g = P ∘ (shear j (fun w ↦ b (w + u))).symm := by
    funext y
    simp only [comp_apply, g, shear, Equiv.coe_fn_symm_mk, ContinuousLinearEquiv.apply_symm_apply]
    rw [add_sub_right_comm, hp]
  rw [← he]
  exact hg.comp _ _ (h.2 (g x) (by simp [g, hx]))

theorem IsFiberOrigin.change {z : ℂ} {a b : ℂ → ℂ} (h : IsFiberOrigin P j z b)
    (hd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (fun t ↦ b t - a t) w)
    (x : E) (hx : (j x).1 = z) :
    IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (P ∘ (shear j a).symm) x := by
  let g := fun y : E ↦ j.symm ((j y).1 + 0, (j y).2 + (b (j y).1 - a (j y).1))
  have hg : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ g x :=
    isLocalDiffeomorphAt_fiber_shift j 0 (b := fun t ↦ b t - a t) x (hx.symm ▸ hd)
  have he : (P ∘ (shear j b).symm) ∘ g = P ∘ (shear j a).symm := by
    funext y
    simp only [comp_apply, g, shear, Equiv.coe_fn_symm_mk, ContinuousLinearEquiv.apply_symm_apply,
      add_zero]
    congr 2
    ring
  rw [← he]
  exact hg.comp _ _ (h.2 (g x) (by simp [g, hx]))

theorem exists_global_shear (B : Submodule ℤ ℂ) [DiscreteTopology B] [IsZLattice ℝ B]
    (h : ∀ x, ∃ b, ∀ᶠ z in 𝓝 x, IsFiberOrigin P j z b)
    (ht : ∀ u ∈ B, ∃ c : ℂ → ℂ, Differentiable ℂ c ∧
      ∀ z w : ℂ, P (z + u, w + c z) = P (z, w)) :
    ∃ (v : ℂ → ℂ) (L : ℂ →L[ℝ] ℂ), Continuous v ∧ (∀ u : B, Periodic v (u : ℂ)) ∧
      IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞
        (P ∘ (shear j (fun z ↦ v z + L z)).symm) := by
  have hs : ∀ z b, IsFiberOrigin P j z b → ∀ u ∈ B,
      IsFiberOrigin P j (z - u) (fun w ↦ b (w + u)) := by
    intro z b hb u hu
    obtain ⟨c, hc, he⟩ := ht u hu
    exact hb.shift hc he
  obtain ⟨v, L, hv, hp, hh⟩ := exists_lattice_correction B (IsFiberOrigin P j)
    h (fun _ _ hb ↦ hb.1) (fun _ _ _ hb he ↦ hb.congr he) hs
    (fun _ _ _ ha hb ↦ ha.differentiableAt_sub hb)
  refine ⟨v, L, hv, hp, fun x ↦ ?_⟩
  obtain ⟨b, hb, hd⟩ := hh (j x).1
  apply hb.self_of_nhds.change _ x rfl
  simpa only [← sub_sub] using hd

end ComplexGeometry
