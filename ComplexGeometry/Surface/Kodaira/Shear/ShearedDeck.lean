module

public import ComplexGeometry.Surface.EllipticBundle.Adapted
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Local coordinates on a further étale quotient of an elliptic bundle

The lifted map is holomorphic in sheared coordinates. Its horizontal
component is holomorphic on each vertical line. If that component
factors through the base, the induced map on the base and the restrictions
to all lifted fibers are holomorphic.
-/

public section

open Function Filter Set Module
open scoped Manifold ContDiff Topology commutatorElement

namespace ComplexGeometry.EllipticCoordinates

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
  {B F : Submodule ℤ ℂ} [DiscreteTopology B] [DiscreteTopology F] [IsZLattice ℝ F]
  {f : X → EllipticQuotient B} (t : EllipticCoordinates E B F f)
  {π : X → Y} (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π)

include hπ

omit [IsManifold 𝓘(ℂ, E) ∞ Y] in
theorem exists_shear_postcomp (j : E ≃L[ℂ] ℂ × ℂ) (x : ℂ × ℂ) :
    ∃ b, IsCoverCoordinate (π ∘ t.proj) (shear j b) x := by
  obtain ⟨b, hb⟩ := t.exists_shear j x
  refine ⟨b, ?_⟩
  filter_upwards [hb] with z hz
  exact ⟨hz.1, hz.2.1, hz.2.2.comp _ _ (hπ _)⟩

theorem differentiableAt_sheared_deck (hE : finrank ℂ E = 2)
    (g : deck (π ∘ t.proj)) (x : ℂ × ℂ) :
    ∃ u v : ℂ → ℂ, DifferentiableAt ℂ
      (fun y : ℂ × ℂ ↦
        let w := g • (y.1, y.2 - u y.1)
        (w.1, w.2 + v w.1)) (x.1, x.2 + u x.1) := by
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [hE]; decide)
  obtain ⟨e⟩ : Nonempty (E ≃ₗ[ℂ] ℂ × ℂ) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp [finrank_prod, hE])
  let j := e.toContinuousLinearEquiv
  obtain ⟨u, hu⟩ := t.exists_shear_postcomp hπ j x
  obtain ⟨v, hv⟩ := t.exists_shear_postcomp hπ j (g • x)
  have hd := (hu.compare (continuous_const_smul g).continuousAt (deck.proj_smul g) hv).1
  have h := j.differentiable.differentiableAt.comp _
    (hd.comp (x.1, x.2 + u x.1) j.symm.differentiable.differentiableAt)
  refine ⟨u, v, ?_⟩
  change DifferentiableAt ℂ (j ∘ ((shear j v ∘ (fun y ↦ g • y) ∘
    (shear j u).symm) ∘ j.symm)) (x.1, x.2 + u x.1) at h
  simpa only [comp_def, shear, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    ContinuousLinearEquiv.apply_symm_apply] using h

theorem differentiable_fst_vertical (hE : finrank ℂ E = 2)
    (g : deck (π ∘ t.proj)) (z : ℂ) :
    Differentiable ℂ (fun w : ℂ ↦ (g • (z, w)).1) := by
  intro w
  obtain ⟨u, v, hd⟩ := t.differentiableAt_sheared_deck hπ hE g (z, w)
  have hi : DifferentiableAt ℂ (fun r : ℂ ↦ (z, r + u z)) w := by fun_prop
  have h := hd.fst.comp w hi
  simpa only [comp_def, add_sub_cancel_right] using h

theorem differentiable_induced_base (hE : finrank ℂ E = 2)
    (g : deck (π ∘ t.proj)) {a : ℂ → ℂ} (ha : ∀ x : ℂ × ℂ, (g • x).1 = a x.1) :
    Differentiable ℂ a := by
  intro z
  obtain ⟨u, v, hd⟩ := t.differentiableAt_sheared_deck hπ hE g (z, 0)
  have hi : DifferentiableAt ℂ (fun r : ℂ ↦ (r, 0 + u z)) z := by fun_prop
  have h := hd.fst.comp z hi
  simpa only [comp_def, ha] using h

theorem differentiable_snd_vertical (hE : finrank ℂ E = 2)
    (g : deck (π ∘ t.proj)) {a : ℂ → ℂ} (ha : ∀ x : ℂ × ℂ, (g • x).1 = a x.1) (z : ℂ) :
    Differentiable ℂ (fun w : ℂ ↦ (g • (z, w)).2) := by
  intro w
  obtain ⟨u, v, hd⟩ := t.differentiableAt_sheared_deck hπ hE g (z, w)
  have hi : DifferentiableAt ℂ (fun r : ℂ ↦ (z, r + u z)) w := by fun_prop
  have h := (hd.snd.comp w hi).sub_const (v (a z))
  simpa only [comp_def, ha, add_sub_cancel_right] using h

end ComplexGeometry.EllipticCoordinates
