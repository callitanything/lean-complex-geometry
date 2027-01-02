module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import TauCeti.Geometry.Manifold.Complex.Orientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import ComplexGeometry.Surface.Period.Pointwise.Support
public import ComplexGeometry.Surface.Period.Trace.Criterion

/-!
# Cutting off a primitive near a closed set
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

/-- A single primitive on the given set, with smooth germs. -/
def HasPrimitive (β : Two) (U : Set M) : Prop :=
  ∃ α : RoughForm J M ℝ 1, ∀ x ∈ U, ∃ δ : One,
    (∀ᶠ y in 𝓝 x, α y = δ.val y) ∧ mextDeriv δ.val x = β.val x

omit [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] in
theorem smooth_of_germs (ψ : RoughForm J M ℝ 1)
    (hψ : ∀ x : M, ∃ η : RoughForm J M ℝ 1, IsSmoothForm J ∞ η ∧
      ∀ᶠ y in 𝓝 x, ψ y = η y) : IsSmoothForm J ∞ ψ := by
  rw [isSmoothForm_def]
  intro x
  obtain ⟨η,hη,he⟩ := hψ x
  refine (((isSmoothForm_def _ _).mp hη) x).congr_of_eventuallyEq ?_
  filter_upwards [he] with y hy
  simp only [hy]

theorem HasPrimitive.cutoff {β : Two} {U K : Set M} (ha : HasPrimitive β U)
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) :
    ∃ η : One, ∀ x ∈ K, (β + D η).val x = 0 := by
  obtain ⟨α,hα⟩ := ha
  obtain ⟨f,h0,h1,-⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed J
    (n:=⊤) hU.isClosed_compl hK (Set.disjoint_left.mpr fun _ h hu ↦ h (hKU hu))
  let ψ : RoughForm J M ℝ 1 := fun x ↦ f x • α x
  have hψ : IsSmoothForm J ∞ ψ := by
    apply smooth_of_germs
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨δ,hδ,-⟩ := hα x hx
      refine ⟨_,δ.isSmoothForm.fun_smul f.contMDiff,?_⟩
      filter_upwards [hδ] with y hy
      simp only [ψ,hy]
    · refine ⟨_,(0 : One).isSmoothForm,?_⟩
      filter_upwards [h0.filter_mono (nhds_le_nhdsSet (show x ∈ Uᶜ from hx))] with y hy
      simp [ψ,hy]
  let μ : One := ⟨ψ,hψ.mem_smoothBundleForms⟩
  refine ⟨-μ,fun x hx ↦ ?_⟩
  obtain ⟨δ,hδ,hxδ⟩ := hα x (hKU hx)
  have hg : ∀ᶠ y in 𝓝 x, ψ y = δ.val y := by
    filter_upwards [h1.filter_mono (nhds_le_nhdsSet hx),hδ] with y hy hy'
    simp only [ψ,hy,hy',one_smul]
  have hd : mextDeriv μ.val x = β.val x := (mextDeriv_congr_of_eventuallyEq hg).trans hxδ
  rw [map_neg,← sub_eq_add_neg,Submodule.coe_sub,mextDerivₗ_apply,Pi.sub_apply,hd,sub_self]

end ComplexGeometry.SurfaceAnalysis.Pointwise
