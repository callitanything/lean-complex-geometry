module

import ComplexGeometry.Manifold.DifferentialForm.ComplexPrimitive.Parametrization
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import ComplexGeometry.Surface.Period.Pointwise.Trace
public import ComplexGeometry.Surface.Period.Potential.CauchyRiemann
public import TauCeti.Geometry.Manifold.Complex.Orientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Local solutions of the complex primitive equation
-/

@[expose] public noncomputable section

open ComplexGeometry Complex Filter Function Set TauCeti ContinuousAlternatingMap
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry.SurfaceAnalysis.Potentials
namespace ComplexGeometry.SurfaceAnalysis.Primitive
set_option maxHeartbeats 1340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]
set_option Elab.async false
local notation "J" => 𝓘(ℝ,E)

variable {η : SmoothForm 𝓘(ℝ,E) M ℝ 1}

theorem exists_local (hi : ∀ x, Invariant (E:=E) (mextDeriv η.val x)) (x : M) :
    ∃ u : M → ℂ, ∀ᶠ y in 𝓝 x,
      ContMDiffAt J 𝓘(ℝ,ℂ) ∞ u y ∧ ∀ v : E, defect E u y v = -(η.val y ![v]) := by
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let c := chartAt E x
  have hs : c.source ∈ 𝓝 x := c.open_source.mem_nhds (mem_chart_source E x)
  have ht : c.target ∈ 𝓝 (c x) := c.open_target.mem_nhds (c.map_source (mem_chart_source E x))
  apply of_param hi x (f:=c.symm ∘ e.symm) (g:=e ∘ c)
  · have hw : e.symm (e (c x)) ∈ c.target := by simpa using c.map_source (mem_chart_source E x)
    filter_upwards [e.symm.continuous.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds hw)] with z hz
    have h := (contMDiffOn_chart_symm (x:=x) (I:=𝓘(ℂ,E)) (n:=∞)).contMDiffAt
      (c.open_target.mem_nhds (show e.symm z ∈ c.target from hz))
    exact h.comp z e.symm.contDiff.contMDiff.contMDiffAt
  · filter_upwards [hs] with y hy
    have h := (contMDiffOn_chart (x:=x) (I:=𝓘(ℂ,E)) (n:=∞)).contMDiffAt (c.open_source.mem_nhds hy)
    exact e.contDiff.contMDiff.contMDiffAt.comp y h
  · filter_upwards [hs] with y hy
    simp [Function.comp_apply, c.left_inv hy]

end ComplexGeometry.SurfaceAnalysis.Primitive
