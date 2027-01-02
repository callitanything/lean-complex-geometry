module

public import ComplexGeometry.Surface.Period.Pointwise.Support
public import ComplexGeometry.Surface.Intersection.Positive.Rank
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import ComplexGeometry.Surface.Period.Pointwise.Integral
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.ReduceModChar
public import ComplexGeometry.Surface.Period.Trace.Criterion
import TauCeti.Geometry.Manifold.DeRham.Map

/-!
# Simultaneous pairings of two-forms
-/

@[expose] public noncomputable section

open Module TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace ComplexGeometry.SurfaceAnalysis.Pointwise
open ComplexGeometry.SurfaceAnalysis.Potentials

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

local notation "DR" => deRhamCohomology J M 2
local notation "classOf" => deRhamCohomology.mk J (M:=M) 2

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]

theorem positive_sum_of_pairings (u v : I → Two) (s : ℝ) (hs : s ≠ 0)
    (hu : ∀ i, u i ∈ Z) (hv : ∀ i, v i ∈ Z)
    (he : ∀ i j, integrated M h (u i) (v j) = if i = j then s else 0)
    (hd : Fintype.card I = finrank ℤ (ComplexGeometry.IntegralHomology M 2))
    (β : Two) (hb : β ∈ Z) (hpos : 0 < integrated M h β β) :
    ∃ c : I → ℝ, 0 < integrated M h (∑ i, c i • u i) (∑ i, c i • u i) := by
  let t : I → Z := fun i ↦ ⟨u i,hu i⟩
  let z : I → DR := fun i ↦ classOf (t i)
  have hsum (c : I → ℝ) :
      (∑ i, c i • t i : Z).val = ∑ i, c i • u i := by
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower,t]
  have hz : LinearIndependent ℝ z := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hc' : classOf (∑ i, c i • t i) = 0 := by
      simpa only [map_sum,map_smul] using (show ∑ i, c i • classOf (t i) = 0 from hc)
    rw [deRhamCohomology.mk_eq_zero_iff,hsum,exactForms_succ] at hc'
    obtain ⟨η,hη⟩ : ∑ i, c i • u i ∈ LinearMap.range D := hc'
    have hh := exact_pair h (hv j) η
    rw [hη,map_sum,LinearMap.sum_apply] at hh
    simp [map_smul,LinearMap.smul_apply,he,smul_eq_mul,hs] at hh
    exact hh
  let B := basisOfLinearIndependentOfCardEqFinrank hz (hd.trans (Betti.deRham_rank h).symm)
  let c := B.repr (classOf ⟨β,hb⟩)
  have hh : classOf (∑ i, c i • t i) = classOf ⟨β,hb⟩ := by
    simpa only [map_sum,map_smul,c,B,coe_basisOfLinearIndependentOfCardEqFinrank,z] using
      B.sum_repr (classOf ⟨β,hb⟩)
  rw [deRhamCohomology.mk_eq_mk_iff,hsum,exactForms_succ] at hh
  obtain ⟨η,hη⟩ : ∑ i, c i • u i - β ∈ LinearMap.range D := hh
  refine ⟨c,?_⟩
  rw [show ∑ i, c i • u i = β + D η from by rw [hη];abel,shift_pair h hb hb]
  exact hpos

end ComplexGeometry.SurfaceAnalysis.Pointwise
