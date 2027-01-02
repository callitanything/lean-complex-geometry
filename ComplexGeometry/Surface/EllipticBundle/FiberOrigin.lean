module

public import ComplexGeometry.Surface.EllipticBundle.Adapted
import ComplexGeometry.Manifold.Covering.Lift.LocalLift

/-!
# Local holomorphic fiber coordinates after changing the origin

A continuous presentation of a bundle can be made holomorphic near a
vertical line by changing the fiber origin. Two such changes differ by a
holomorphic function.
-/

@[expose] public section

open Function Filter
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

open EllipticCoordinates

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

/-- The coordinate $(z,w) \mapsto (z,w+b(z))$ is holomorphic for the
complex structure induced by the projection near the given line. -/
def IsFiberOrigin (P : ℂ × ℂ → Y) (j : E ≃L[ℂ] ℂ × ℂ) (z : ℂ) (b : ℂ → ℂ) : Prop :=
  ContinuousAt b z ∧ ∀ x : E, (j x).1 = z →
    IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (P ∘ (shear j b).symm) x

namespace IsFiberOrigin

variable {P : ℂ × ℂ → Y} {j : E ≃L[ℂ] ℂ × ℂ} {z : ℂ} {a b : ℂ → ℂ}

theorem congr (h : IsFiberOrigin P j z a) (he : a =ᶠ[𝓝 z] b) : IsFiberOrigin P j z b := by
  refine ⟨h.1.congr_of_eventuallyEq he.symm, fun x hx ↦ ?_⟩
  apply localDiffeomorphAt_congr (h.2 x hx)
  have hc : Tendsto (fun w ↦ (j w).1) (𝓝 x) (𝓝 z) := hx ▸ j.continuous.continuousAt.fst
  filter_upwards [hc.eventually he] with w hw
  simp only [comp_apply, shear, Equiv.coe_fn_symm_mk, hw]

theorem differentiableAt_sub (ha : IsFiberOrigin P j z a) (hb : IsFiberOrigin P j z b) :
    DifferentiableAt ℂ (fun w ↦ a w - b w) z := by
  let g := fun y : E ↦ j.symm ((j y).1, (j y).2 + (a (j y).1 - b (j y).1))
  let x := j.symm (z, 0)
  have hx : (j x).1 = z := by simp [x]
  have hc : ContinuousAt g x := by
    have hj := j.continuous.continuousAt (x := x)
    have h := (ha.1.sub hb.1).comp_of_eq hj.fst hx
    exact j.symm.continuous.continuousAt.comp (hj.fst.prodMk (hj.snd.add h))
  have he : (P ∘ (shear j a).symm) ∘ g = P ∘ (shear j b).symm := by
    funext y
    simp only [comp_apply, shear, Equiv.coe_fn_symm_mk, g, ContinuousLinearEquiv.apply_symm_apply]
    congr 2
    ring
  have hh := isLocalDiffeomorphAt_of_lift (ha.2 (g x) (by simp [g, hx]))
    (hb.2 x hx) hc (EventuallyEq.of_eq he)
  have hd : DifferentiableAt ℂ g x :=
    (hh.contMDiffAt.mdifferentiableAt (by simp)).differentiableAt
  let v := fun w : ℂ ↦ j.symm (w, 0)
  have hv : DifferentiableAt ℂ v z := by unfold v; fun_prop
  have ht := (j.differentiable.differentiableAt.comp x hd).snd.comp z hv
  simpa only [comp_def, v, g, ContinuousLinearEquiv.apply_symm_apply, zero_add] using ht

end IsFiberOrigin

namespace EllipticCoordinates

variable {B F : Submodule ℤ ℂ} [DiscreteTopology B] [DiscreteTopology F]
  [IsZLattice ℝ F] {f : Y → EllipticQuotient B} (t : EllipticCoordinates E B F f)

/-- The same space with a continuously varying choice of fiber origin. -/
noncomputable def shifted (b : ℂ → ℂ) (x : ℂ × ℂ) := t.proj (x.1, x.2 + b x.1)

theorem exists_fiberOrigin_shifted [T2Space Y] (j : E ≃L[ℂ] ℂ × ℂ) {b : ℂ → ℂ} (hb : Continuous b)
    (x : ℂ) : ∃ a, ∀ᶠ z in 𝓝 x, IsFiberOrigin (t.shifted b) j z a := by
  obtain ⟨u, hu⟩ := t.exists_shear_near_fiber j x
  refine ⟨fun w ↦ u w + b w, ?_⟩
  filter_upwards [hu] with z hz
  have h : ContinuousAt u z := by
    have hc := (hz 0).continuousAt.comp_of_eq (show ContinuousAt (fun w : ℂ ↦ (w, (0 : ℂ))) z
      from continuousAt_id.prodMk continuousAt_const) rfl
    have hj := (j.continuous.continuousAt.comp hc).snd
    simpa [comp_def, shear] using hj
  refine ⟨h.add hb.continuousAt, fun p hp ↦ ?_⟩
  have he : t.shifted b ∘ (shear j (fun w ↦ u w + b w)).symm = t.proj ∘ (shear j u).symm := by
    funext y
    simp [shear, shifted, ← sub_sub]
  rw [he]
  have hn := (hz ((j p).2 - u z)).chart
  have he' : shear j u (z, (j p).2 - u z) = p := by
    simp only [shear, Equiv.coe_fn_mk, sub_add_cancel, ← hp, Prod.mk.eta,
      ContinuousLinearEquiv.symm_apply_apply]
  rwa [he'] at hn

end EllipticCoordinates

end ComplexGeometry
