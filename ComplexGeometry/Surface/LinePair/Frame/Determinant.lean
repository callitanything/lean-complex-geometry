module

public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Whitney
public import ComplexGeometry.LineBundle.Bundle
public import ComplexGeometry.LineBundle.Section.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.LinePair.Frame.Euler
public import ComplexGeometry.Surface.LinePair.Frame.SmoothBundle

/-!
# The smooth determinant in line bundle coordinates
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology Bundle TauCeti ComplexGeometry Module
open scoped ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.Singular
namespace ComplexGeometry.SurfaceAnalysis
variable {E X : Type} {ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [ConnectedSpace X] (h : finrank ℂ E = 2) (L : LineCocycle E X ι)
attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 320
set_option synthInstance.maxHeartbeats 290000
set_option backward.isDefEq.respectTransparency false

open scoped Bundle Topology
open Filter Set

def det₂ (p t : ℂ × ℂ) : ℂ := p.1 * t.2 - p.2 * t.1
abbrev P (x : X) := L.bundleCore.Fiber x × (L.power (-1)).bundleCore.Fiber x

def val₂ {x : X} (v : P L x) : ℂ × ℂ := v

def coord₂ (x y : X) (v : P L y) : ℂ × ℂ :=
  (trivializationAt (ℂ × ℂ) (P L) x ⟨y,v⟩).2

omit [FiniteDimensional ℂ E] [T2Space X] [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [ConnectedSpace X] in
theorem det_coord (x y : X) (hy : y ∈ L.domain (L.indexAt x)) (s t : P L y) :
    det₂ (coord₂ L x y s) (coord₂ L x y t) = det₂ (val₂ L s) (val₂ L t) := by
  let a := L.factor (L.indexAt y) (L.indexAt x) y
  have ha : a ≠ 0 := L.factor_ne_zero (L.mem_domain y) hy
  have ev (v : P L y) :
      coord₂ L x y v = (a * (val₂ L v).1, a ^ (-1 : ℤ) * (val₂ L v).2) := rfl
  rw [ev,ev]
  simp only [det₂,zpow_neg_one]
  field_simp

omit [FiniteDimensional ℂ E] [T2Space X] [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [ConnectedSpace X] in
theorem smooth_det (s t : ContMDiffSection 𝓘(ℝ,E) (ℂ × ℂ) ∞ (P L)) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ fun x ↦ det₂ (val₂ L (s x)) (val₂ L (t x)) := by
  intro x
  have h (u : ContMDiffSection 𝓘(ℝ,E) (ℂ × ℂ) ∞ (P L)) :
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ × ℂ) ∞ (fun y ↦ coord₂ L x y (u y)) x :=
    (contMDiffAt_section_iff x).mp (u.contMDiff x)
  have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞
      (fun y ↦ det₂ (coord₂ L x y (s y)) (coord₂ L x y (t y))) x := by
    have hd : ContDiff ℝ ∞ (fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦ det₂ q.1 q.2) := by
      unfold det₂
      fun_prop
    exact hd.contMDiff.contMDiffAt.comp x ((h s).prodMk_space (h t))
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [(L.domain _).isOpen.mem_nhds (L.mem_domain x)] with y hy
  exact (det_coord L x y hy _ _).symm

end ComplexGeometry.SurfaceAnalysis
