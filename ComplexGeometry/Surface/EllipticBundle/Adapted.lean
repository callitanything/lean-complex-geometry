module

import ComplexGeometry.Surface.EllipticBundle.Local
public import ComplexGeometry.Manifold.Canonical.Descent.CoverCoordinate
import ComplexGeometry.Manifold.Product.ProductCharts
public import ComplexGeometry.Surface.EllipticBundle.Coordinates
import ComplexGeometry.Manifold.Covering.Lift.LocalLift

/-!
# Local volume coordinates on the universal cover of an elliptic bundle

A continuous shear removes the translation term of the local fiber
coordinate. This gives an atlas in which all transitions over the
identity have unit Jacobian.
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.EllipticCoordinates

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]
  {B F : Submodule ℤ ℂ} [DiscreteTopology B] [DiscreteTopology F]
  {f : Y → EllipticQuotient B} (t : EllipticCoordinates E B F f)

/-- Change of fiber origin followed by a fixed identification with the model space. -/
def shear (j : E ≃L[ℂ] ℂ × ℂ) (b : ℂ → ℂ) : (ℂ × ℂ) ≃ E where
  toFun x := j.symm (x.1, x.2 + b x.1)
  invFun u := ((j u).1, (j u).2 - b (j u).1)
  left_inv := by intro x; simp
  right_inv := by intro u; simp

theorem shear_regular (j : E ≃L[ℂ] ℂ × ℂ) (b : ℂ → ℂ) (x : ℂ × ℂ)
    (hb : ContinuousAt b x.1) :
    ContinuousAt (shear j b) x ∧ ContinuousAt (shear j b).symm (shear j b x) := by
  have he : (j (shear j b x)).1 = x.1 := by simp [shear]
  refine ⟨j.symm.continuous.continuousAt.comp
    (continuousAt_fst.prodMk (continuousAt_snd.add (hb.comp continuousAt_fst))), ?_⟩
  have hc := j.continuous.continuousAt (x := shear j b x)
  exact hc.fst.prodMk (hc.snd.sub (hb.comp_of_eq hc.fst he))

variable [IsZLattice ℝ F] [T2Space Y]

theorem exists_shear_near_fiber (j : E ≃L[ℂ] ℂ × ℂ) (u : ℂ) :
    ∃ b, ∀ᶠ z in 𝓝 u, ∀ w : ℂ, IsCoverCoordinate t.proj (shear j b) (z, w) := by
  obtain ⟨U, hu, ⟨c⟩⟩ := t.bundle.exists_chart (translationProjection B u)
  obtain ⟨k, a, ha⟩ := t.eventually_chart c hu
  let b := fun u ↦ (k : ℂ)⁻¹ * a u
  let e := shear j b
  let q := Prod.map (translationProjection B)
    (fun w : ℂ ↦ translationProjection F ((k : ℂ) * w))
  have hq : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ∞ q := by
    let d := (LinearEquiv.smulOfUnit (M := ℂ) k).toContinuousLinearEquiv.toDiffeomorph
    exact isLocalDiffeomorph_prod_domain (isLocalDiffeomorph_translationProjection B)
      (fun z ↦ (d.isLocalDiffeomorph z).comp _ _ (isLocalDiffeomorph_translationProjection F _))
  refine ⟨b, ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr ha] with z hz
  intro w
  filter_upwards [continuousAt_fst (p := (z, w)) (eventually_eventually_nhds.mpr hz)] with y hy
  have h := Filter.Eventually.self_of_nhds hy
  obtain ⟨he, he'⟩ := shear_regular j b y (continuousAt_const.mul h.2.1)
  refine ⟨he, he', ?_⟩
  have hf : (j (e y)).1 = y.1 := by simp [e, shear]
  have hm : q (j (e y)) ∈ c.chart.target := by
    apply c.mem_target
    change translationProjection B (j (e y)).1 ∈ U
    rw [hf]
    exact h.1
  have hd := (j.toDiffeomorph.isLocalDiffeomorph (e y)).comp _ _ ((hq (j (e y))).comp _ _
    (c.chart.symm.isLocalDiffeomorphAt _ _ _ hm))
  apply localDiffeomorphAt_congr hd
  have hs : Tendsto (fun u ↦ (j u).1) (𝓝 (e y)) (𝓝 y.1) :=
    hf ▸ (j.continuous.continuousAt (x := e y)).fst
  filter_upwards [hs hy] with u h'
  change c.coord (translationProjection B (j u).1) (translationProjection F ((k : ℂ) * (j u).2)) =
    t.proj ((j u).1, (j u).2 - b (j u).1)
  rw [h'.2.2, mul_sub, show (k : ℂ) * b (j u).1 = a (j u).1 from
    mul_inv_cancel_left₀ k.ne_zero _, sub_add_cancel]

theorem exists_shear (j : E ≃L[ℂ] ℂ × ℂ) (x : ℂ × ℂ) :
    ∃ b, IsCoverCoordinate t.proj (shear j b) x := by
  obtain ⟨b, hb⟩ := t.exists_shear_near_fiber j x.1
  exact ⟨b, hb.self_of_nhds x.2⟩

end ComplexGeometry.EllipticCoordinates
