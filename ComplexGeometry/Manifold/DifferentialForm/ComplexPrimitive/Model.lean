module

import ComplexGeometry.Manifold.DifferentialForm.ComplexPrimitive.Equation
public import TauCeti.Analysis.Complex.Wirtinger.Polydisc
public import ComplexGeometry.Surface.Period.Potential.CauchyRiemann
public import Mathlib.LinearAlgebra.Pi
public import ComplexGeometry.Manifold.DifferentialForm.ComplexPrimitive.Coefficient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Solving the primitive equation in the model space
-/

@[expose] public noncomputable section

open Complex Filter Function Set TauCeti
open scoped Topology ContDiff Manifold
namespace ComplexGeometry.SurfaceAnalysis.Primitive

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {a : (ι → ℂ) → (ι → ℂ) →L[ℝ] ℝ} {z : ι → ℂ} {u : (ι → ℂ) → ℂ}

theorem solve_model (ha : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ a y ∧ InvariantAt a y) :
    ∃ f : (ι → ℂ) → ℂ, ∀ᶠ y in 𝓝 z,
      ContDiffAt ℝ ∞ f y ∧ ∀ v, Potentials.defect (ι → ℂ) f y v = -(a y v) := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ha
  let U (i : ι) := Metric.ball (z i) r
  have hu (y : ι → ℂ) (hy : y ∈ univ.pi U) : ContDiffAt ℝ ∞ a y ∧ InvariantAt a y := by
    apply hs
    exact Metric.mem_ball.mpr ((dist_pi_lt_iff hr).mpr (fun i ↦ hy i (mem_univ i)))
  let f (j : ι) := coeff a (Pi.single j 1)
  have hf (j : ι) : ContDiffOn ℝ ∞ (f j) (univ.pi U) :=
    fun y hy ↦ (coeff_smooth (hu y hy).1 _).contDiffWithinAt
  have hc (y : ι → ℂ) (hy : y ∈ univ.pi U) (i j : ι) :
      conjWirtingerDeriv (f j) y (Pi.single i 1) =
        conjWirtingerDeriv (f i) y (Pi.single j 1) :=
    closed ((hu y hy).1.differentiableAt (by simp)) (hu y hy).2 _ _
  obtain ⟨g,hg⟩ := exists_contDiffAt_conjWirtingerDeriv_apply_single_eventually_eq_of_pi
    (U:=U) (fun _ ↦ Metric.isOpen_ball) hf hc
    (K:=fun i ↦ {z i}) (fun _ ↦ isCompact_singleton)
    (fun _ ↦ singleton_subset_iff.mpr (Metric.mem_ball_self hr))
  refine ⟨g,?_⟩
  have he := hg.filter_mono (nhds_le_nhdsSet (show z ∈ univ.pi (fun i ↦ {z i}) from
    fun _ _ ↦ rfl))
  exact he.mono fun y hy ↦ ⟨hy.1, coefficient_defect (a:=a) hy.2⟩

end ComplexGeometry.SurfaceAnalysis.Primitive
