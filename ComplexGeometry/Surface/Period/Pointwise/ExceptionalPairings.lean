module

public import ComplexGeometry.Surface.Period.Pointwise.Strictness
public import ComplexGeometry.Surface.Period.Pointwise.Pairings
public import ComplexGeometry.Surface.Intersection.Positive.Restriction
public import ComplexGeometry.Surface.Period.Trace.ComparisonTheorem
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.Positive.OrthogonalExtension
public import ComplexGeometry.Surface.Period.Pointwise.Representatives
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology
public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Basic
import ComplexGeometry.Surface.Intersection.Positive.Strictness
import ComplexGeometry.Surface.Metric.SelfDual.ClosedForm
import ComplexGeometry.Surface.Period.Pointwise.Vanishing
import ComplexGeometry.Surface.Period.Trace.IndexCriterion
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import ComplexGeometry.Surface.Intersection.Curvature.Pairing
public import ComplexGeometry.Surface.Intersection.Positive.IntegralExpansion
public import ComplexGeometry.Surface.Intersection.Positive.Orientation
public import ComplexGeometry.Surface.Period.Pointwise.Nonpositive
public import ComplexGeometry.Surface.Period.Pointwise.Orthogonality
public import ComplexGeometry.Surface.Period.Pointwise.Positive
public import ComplexGeometry.Surface.Period.Trace.Criterion
import TauCeti.Geometry.Manifold.DeRham.Map

/-!
# Positive integral square from two exceptional directions
-/

@[expose] public noncomputable section

open ComplexGeometry Module TauCeti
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

variable [ConnectedSpace M] {G H I : Type} [AddCommGroup G] [Module ℤ G]
  [AddCommGroup H] [Module ℤ H] [Fintype I] [DecidableEq I]
  {b : LinearMap.BilinForm ℤ G} (d : LinearMap.BilinForm ℤ H)
  {e f : G}

omit [ConnectedSpace M] [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] [Fintype I] [DecidableEq I] in
theorem closed_option {u : I → Two} {A : Two} (hu : ∀ i, u i ∈ Z) (ha : A ∈ Z) :
    ∀ i, extendRow u A i ∈ Z := by
  rintro (_|i)
  · exact ha
  · exact hu i

variable [Subsingleton (holomorphicCohomology E M 1)]

include h in
theorem integer_positive
    (r : Representatives (E := E) (M := M) b)
    {A B : Two}
    (he : r.holds e A) (hf : r.holds f B)
    (hi : ∀ x, Invariant (E:=E) (A.val x)) (hj : ∀ x, Invariant (E:=E) (B.val x))
    (hee : b e e = -1) (hff : b f f = -1)
    (hef : b e f = 0) (hfe : b f e = 0)
    (hfree : ∀ s t : ℝ, s ≠ 0 ∨ t ≠ 0 → ∀ u : M → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ u →
      s • A.val + t • B.val + (2 : ℝ) • ddbarForm E u ≠ 0)
    (hs : b.IsSymm) (w : I → H) (x y : I → G) (u v : I → Two)
    (hx : ∀ i, r.holds (x i) (u i)) (hy : ∀ i, r.holds (y i) (v i))
    (hxe : ∀ i, b (x i) e = 0) (hye : ∀ i, b (y i) e = 0)
    (hxf : ∀ i, b (x i) f = 0) (hyf : ∀ i, b (y i) f = 0)
    (hp : ∀ i j, b (x i) (x j) = d (w i) (w j))
    (hxy : ∀ i j, b (x i) (y j) = if i = j then 1 else 0)
    (hd : Fintype.card I + 2 = finrank ℤ (IntegralHomology M 2)) :
    ∃ z : H, 0 < d z z := by
  obtain ⟨k,g,hg⟩ := exists_family (E:=E) (M:=M)
  have ht := traces_of_index g h hg (scalar_index_zero g h hg)
  have hn := integrated_strict h (r.closed he) (r.closed hf) hi hj (values g) hg ht hfree
  have hq := (r.integralMatch h).exceptional_strict he hf hee hff hef hfe hn
  by_contra! hneg
  obtain ⟨hdual,hno⟩ := (r.integralMatch h).drop_two d he hf hee hff hef hfe hq
    hs w x y hx hy hxe hye hxf hyf hp hxy hneg
  obtain ⟨β,hβ,hpos⟩ := Hodge.exists_positive_closed (M:=M) h
  have hb : β ∈ Z := (mem_closedForms J β).mpr hβ
  have hp' : 0 < integrated M h β β := by rw [integrated_square,square_wedge]; exact hpos
  have hc : Fintype.card (Option (Option I)) = finrank ℤ (IntegralHomology M 2) := by
    simpa only [Fintype.card_option,Nat.add_assoc] using hd
  have hc₁ := closed_option (closed_option (fun i ↦ r.closed (hx i)) (r.closed he)) (r.closed hf)
  have hc₂ := closed_option (closed_option (fun i ↦ r.closed (hy i))
    ((closedForms J M 2).neg_mem (r.closed he))) ((closedForms J M 2).neg_mem (r.closed hf))
  obtain ⟨c,hc'⟩ := positive_sum_of_pairings h _ _ _ (neg_ne_zero.mpr hq.ne) hc₁ hc₂ hdual hc β hb hp'
  exact (hno c).not_gt hc'

end ComplexGeometry.SurfaceAnalysis.Pointwise
