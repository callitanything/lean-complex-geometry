module

public import ComplexGeometry.Surface.Period.Pointwise.Representatives
import ComplexGeometry.Surface.Period.Trace.ComparisonTheorem
import ComplexGeometry.Surface.Period.Pointwise.Nonpositive
import ComplexGeometry.Surface.Intersection.Positive.Orientation
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import ComplexGeometry.Surface.Period.Trace.IndexCriterion
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# A positive square and the trace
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

open ComplexGeometry.SurfaceAnalysis.Potentials

variable [ConnectedSpace M] {G H I : Type*} [AddCommGroup G] [Module ℤ G]
  [AddCommGroup H] [Module ℤ H] [Fintype I]
  {b : LinearMap.BilinForm ℤ G} (d : LinearMap.BilinForm ℤ H)
  {e f : G}

theorem integral_positive
    (r : Representatives (E := E) (M := M) b)
    {β γ : SmoothForm 𝓘(ℝ,E) M ℝ 2}
    (he : r.holds e β) (hf : r.holds f γ)
    (hi : ∀ x, ComplexGeometry.SurfaceAnalysis.Pointwise.Invariant (E:=E) (β.val x)) (hj : ∀ x, ComplexGeometry.SurfaceAnalysis.Pointwise.Invariant (E:=E) (γ.val x))
    (hee : b e e = -1) (hff : b f f = -1)
    (hef : b e f = 0) (hfe : b f e = 0)
    (w : I → H) (x : I → G) (u : I → Two) (c : I → ℝ)
    (hx : ∀ i, r.holds (x i) (u i))
    (hxe : ∀ i, b (x i) e = 0) (hex : ∀ i, b e (x i) = 0)
    (hp : ∀ i j, b (x i) (x j) = d (w i) (w j))
    (hpos : 0 < integrated M h (∑ i, c i • u i) (∑ i, c i • u i)) :
    ∃ z : H, 0 < d z z := by
  obtain ⟨k,v,hv⟩ := exists_family (E:=E) (M:=M)
  have ht := traces_of_index v h hv (scalar_index_zero v h hv)
  have hn := integrated_nonpos h (r.closed he) (r.closed hf) hi hj (values v) hv ht
  exact (r.integralMatch h).positive_integral_self d he hf hee hff hef hfe hn
    w x u c hx hxe hex hp hpos

end ComplexGeometry.SurfaceAnalysis.Pointwise
