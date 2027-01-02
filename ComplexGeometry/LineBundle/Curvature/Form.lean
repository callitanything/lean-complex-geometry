module

public import ComplexGeometry.LineBundle.Curvature.Weight
public import ComplexGeometry.LineBundle.Curvature.Gauge
public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Basic
import ComplexGeometry.LineBundle.Curvature.Logarithm
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
import ComplexGeometry.Surface.Period.Potential.LocalDefect
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Gluing the curvature form
-/

@[expose] public noncomputable section

open TopologicalSpace ComplexGeometry Complex Filter Function Set TauCeti ContinuousAlternatingMap
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry.SurfaceAnalysis.Potentials
namespace ComplexGeometry.SurfaceAnalysis.Curvature
set_option maxHeartbeats 970000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "R" => 𝓘(ℝ,E)
local notation "C" => 𝓘(ℂ,E)
local notation "D" => 𝓘(ℝ,ℂ)
local notation "J" => 𝓘(ℂ)

variable {x : M}

variable {ι : Type*} {L : LineCocycle E M ι} (a : Weight L)
variable [T2Space M]

theorem gauge_local {u : M → ℝ} {z : M → ℂ}
    (hu : ∀ᶠ y in 𝓝 x, ContMDiffAt R 𝓘(ℝ) ∞ u y)
    (hz : ∀ᶠ y in 𝓝 x, ContMDiffAt R D ∞ z y) :
    ∃ η : SmoothForm R M ℝ 1,
      ∀ᶠ y in 𝓝 x, (∀ v : E, η.val y ![v] = defect E (gauge u z) y v) ∧
        mextDeriv η.val y = (-2 : ℝ) • ddbarForm E u y := by
  simpa only [gauge_im] using defect_local (f:=gauge u z)
    ((hu.and hz).mono fun _ h ↦ gauge_smooth h.1 h.2)

namespace Weight

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] in
theorem smooth_near {i : ι} (hi : x ∈ L.domain i) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt R 𝓘(ℝ) ∞ (a.u i) y :=
  ((L.domain i).isOpen.eventually_mem hi).mono fun y hy ↦ a.smooth i y hy

theorem consistent {i j : ι} (hi : x ∈ L.domain i) (hj : x ∈ L.domain j) :
    (-2 : ℝ) • ddbarForm E (a.u i) x = (-2 : ℝ) • ddbarForm E (a.u j) x := by
  have huv := ((L.domain i).isOpen.eventually_mem hi).and ((L.domain j).isOpen.eventually_mem hj)
  obtain ⟨z,hz⟩ := branch (huv.mono fun y hy ↦ contMDiffAt_real
    (factor_smooth L hy.1 hy.2)) (L.factor_ne_zero hi hj)
  obtain ⟨η,hη⟩ := gauge_local (z:=fun _ ↦ 0) (a.smooth_near hi) (Eventually.of_forall
    (fun _ ↦ contMDiffAt_const))
  obtain ⟨θ,hθ⟩ := gauge_local (a.smooth_near hj) (hz.mono fun _ hy ↦ hy.1)
  have he : ∀ᶠ y in 𝓝 x, η.val y = θ.val y := by
    filter_upwards [huv,hη,hθ,hz.eventually_nhds,huv.eventually_nhds] with y hy ha hb hg hu
    have h := defect_change (z:=fun _ ↦ 0) (w:=z) contMDiffAt_const hg.self_of_nhds.1
      (factor_smooth L hy.1 hy.2) (hg.mono fun t ht ↦ by simpa using ht.2)
      (a.smooth i y hy.1) (a.smooth j y hy.2) (hu.mono fun t ht ↦ a.glue i j t ht.1 ht.2)
    ext v
    have ht : v = ![v 0] := by funext k; fin_cases k; rfl
    rw [ht,ha.1,hb.1,h]
  rw [←hη.self_of_nhds.2,←hθ.self_of_nhds.2]
  exact mextDeriv_congr_of_eventuallyEq he

def raw : RoughForm R M ℝ 2 := fun y ↦ (-2 : ℝ) • ddbarForm E (a.u (L.indexAt y)) y

theorem raw_eq {i : ι} (hi : x ∈ L.domain i) :
    a.raw x = (-2 : ℝ) • ddbarForm E (a.u i) x :=
  a.consistent (L.mem_domain x) hi

end Weight
end ComplexGeometry.SurfaceAnalysis.Curvature
