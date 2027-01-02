module

import ComplexGeometry.Surface.Period.Pointwise.Orthogonality
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import ComplexGeometry.Surface.Intersection.Positive.Proportionality
public import ComplexGeometry.Surface.Period.Pointwise.Cutoff
public import ComplexGeometry.Surface.Period.Pointwise.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Matching pairings on representatives
-/

@[expose] public noncomputable section

open ContinuousAlternatingMap Complex Module TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace ComplexGeometry.SurfaceAnalysis.Pointwise
open ComplexGeometry.SurfaceAnalysis.Potentials TopologicalSpace Filter Set
open scoped Topology

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M]

local notation "J" => 𝓘(ℝ,E)
local notation "Two" => SmoothForm J M ℝ 2
set_option maxHeartbeats 940000
set_option backward.isDefEq.respectTransparency false
variable (h : finrank ℂ E = 2)

local notation "One" => SmoothForm J M ℝ 1
local notation "Z" => closedForms J M 2
local notation "D" => mextDerivₗ J (F:=ℝ) 1

variable {G : Type*} [AddCommGroup G] [Module ℤ G]
    (b : LinearMap.BilinForm ℤ G)

/-- An integral class with a closed representative and the open sets on which
the representative has a primitive. -/
structure Representatives where
  holds : G → Two → Prop
  add : ∀ {x y u v}, holds x u → holds y v → holds (x+y) (u+v)
  mult : ∀ {x u}, holds x u → ∀ k : ℤ, holds (k • x) ((k : ℝ) • u)
  closed : ∀ {x u}, holds x u → u ∈ Z
  cover : ∀ {x y u v}, holds x u → holds y v → b x y = 0 →
    ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ (∀ a : M, a ∈ U ∨ a ∈ V) ∧
      HasPrimitive u U ∧ HasPrimitive v V

def Representatives.integralMatch (r : Representatives (E:=E) (M:=M) b) :
    Matched b (integrated M h) where
  holds := r.holds
  add := r.add
  mult := r.mult
  vanish hu hv hz := by
    obtain ⟨U,V,hU,hV,hc,hp,hs⟩ := r.cover hu hv hz
    exact integrated_orthogonal h (r.closed hu) (r.closed hv) hU hV hc hp hs

end ComplexGeometry.SurfaceAnalysis.Pointwise
