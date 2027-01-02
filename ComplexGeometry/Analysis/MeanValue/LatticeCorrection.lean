module

import ComplexGeometry.Analysis.MeanValue.MeanCorrection
import ComplexGeometry.Analysis.MeanValue.PeriodicDifference
import ComplexGeometry.Topology.Lattice.UniformLatticeCharts
public import ComplexGeometry.Analysis.MeanValue.CauchyRiemann
public import ComplexGeometry.Analysis.MeanValue.LatticePotentials

/-!
# Correcting local potentials on an elliptic curve

Local continuous functions with holomorphic pairwise differences have
one simultaneous correction by a periodic continuous function and a
real-linear one. The linear term permits arbitrary translation periods
in a global holomorphic coordinate on a covering plane.
-/

public section

open Function Metric Filter
open scoped Topology

namespace ComplexGeometry

variable {B : Submodule ℤ ℂ} [DiscreteTopology B] [IsZLattice ℝ B]

theorem LatticePotentials.exists_correction {r : ℝ} (a : LatticePotentials B (4 * r))
    (hr : 0 < r) :
    ∃ (u : ℂ → ℂ) (c : ℂ), Continuous u ∧ (∀ v : B, Periodic u (v : ℂ)) ∧
      ∀ x, DifferentiableOn ℂ (fun z ↦ a.localFun x z - u z - imaginaryCorrection c z)
        (ball x (3 * r)) := by
  let K := DiscKernel.of_pos hr
  obtain ⟨u, c, hu, hp, he⟩ := K.solve_periodic B (a.difference K)
    (a.continuous_difference K) (a.periodic_difference K)
  let b := a.subtractPeriodic u hu hp
  have hd : ∀ z, b.difference K z = c := by
    intro z
    rw [show b = a.subtractPeriodic u hu hp from rfl,
      a.difference_subtractPeriodic, he, add_sub_cancel_left]
  exact ⟨u, b.obstruction 0, hu, hp, fun x z hz ↦
    (b.differentiable_sub_linear K hd x z hz).differentiableWithinAt⟩

/-- Local form of the correction theorem. The predicate records which
functions are admitted near each point. Only the germ of each function
matters, and admissible functions may be translated by periods. -/
theorem exists_lattice_correction (B : Submodule ℤ ℂ) [DiscreteTopology B] [IsZLattice ℝ B]
    (P : ℂ → (ℂ → ℂ) → Prop)
    (hex : ∀ x, ∃ f, ∀ᶠ z in 𝓝 x, P z f)
    (hcont : ∀ z f, P z f → ContinuousAt f z)
    (hcongr : ∀ z f g, P z f → f =ᶠ[𝓝 z] g → P z g)
    (hshift : ∀ z f, P z f → ∀ u ∈ B, P (z - u) (fun w ↦ f (w + u)))
    (hcompat : ∀ z f g, P z f → P z g → DifferentiableAt ℂ (fun w ↦ f w - g w) z) :
    ∃ (u : ℂ → ℂ) (L : ℂ →L[ℝ] ℂ), Continuous u ∧ (∀ v : B, Periodic u (v : ℂ)) ∧
      ∀ x, ∃ b : ℂ → ℂ, (∀ᶠ z in 𝓝 x, P z b) ∧
        ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ (fun w ↦ b w - u w - L w) z := by
  obtain ⟨R, hR, h⟩ := uniform_lattice_charts B P hex hcont hcongr hshift
  let r := R / 4
  have hr : 0 < r := by unfold r; positivity
  rw [show R = 4 * r by unfold r; ring] at h
  choose f hf hh using h
  let a : LatticePotentials B (4 * r) :=
    { localFun := f
      cont := hf
      compat := by
        intro x y v z hx hy
        apply hcompat _ _ _ _ (hh x _ hx)
        have hv := hshift _ _ (hh y _ hy) v v.property
        rwa [add_sub_cancel_right] at hv }
  obtain ⟨u, c, hu, hp, hd⟩ := a.exists_correction hr
  refine ⟨u, imaginaryCorrection c, hu, hp, fun x ↦ ⟨f x, ?_, ?_⟩⟩
  · exact Filter.eventually_of_mem (ball_mem_nhds x (by positivity : 0 < 4 * r)) (hh x)
  · filter_upwards [ball_mem_nhds x (by positivity : 0 < 3 * r)] with z hz
    exact (hd x z hz).differentiableAt (isOpen_ball.mem_nhds hz)

end ComplexGeometry
