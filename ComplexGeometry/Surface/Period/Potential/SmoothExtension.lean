module

public import ComplexGeometry.Surface.Period.Potential.RealDC
public import Mathlib.Geometry.Manifold.BumpFunction
public import ComplexGeometry.Surface.Period.Potential.Linearity
public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Basic
public import Mathlib.Topology.Sheaves.Init
public import ComplexGeometry.Surface.Period.Potential.SquareForm
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Squared
public import ComplexGeometry.Analysis.Hypersurface.Extremum.IsolatedDiscMaximum
public import ComplexGeometry.Analysis.Hypersurface.Path.AnalyticTrace
public import ComplexGeometry.Analysis.Hypersurface.Path.CodimensionTwo
public import ComplexGeometry.Manifold.Canonical.Ring.Compact
public import ComplexGeometry.Sheaf.Cohomology.DegreeOne.FirstCechRepresentative
public import ComplexGeometry.Surface.Period.Potential.SquarePullback
public import ComplexGeometry.Topology.Covering.Deck.CoverTower
public import TauCeti.Analysis.Complex.Hartogs
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Smooth representatives of local germs
-/

@[expose] public noncomputable section

open Complex Module Filter Function Set TopologicalSpace TauCeti
open ComplexGeometry.SurfaceAnalysis.Pointwise
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold TauCeti.ComplexManifold Topology

namespace ComplexGeometry.SurfaceAnalysis.Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "J" => 𝓘(ℝ,E)

set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false

variable [T2Space M]

theorem extend_germ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : M} {f : M → F} (h : ∀ᶠ y in 𝓝 x, ContMDiffAt J 𝓘(ℝ,F) ∞ f y) :
    ∃ g : M → F, ContMDiff J 𝓘(ℝ,F) ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=J) (c:=x)).mem_iff.mp h
  refine ⟨fun y ↦ b y • f y,?_,?_⟩
  · refine contMDiff_of_tsupport fun y hy ↦ ?_
    exact b.contMDiffAt.smul (hb (tsupport_smul_subset_left _ _ hy))
  · filter_upwards [b.eventuallyEq_one] with y hy
    exact (congrArg (· • f y) hy).trans (one_smul ℝ (f y))

omit [T2Space M] [FiniteDimensional ℂ E] in
theorem smooth_form_of_local {k : ℕ} {φ : RoughForm J M ℝ k}
    (h : ∀ x, ∃ ψ : SmoothForm J M ℝ k, ∀ᶠ y in 𝓝 x, φ y = ψ.val y) :
    IsSmoothForm J ∞ φ := by
  rw [isSmoothForm_def]
  intro x
  obtain ⟨ψ,hψ⟩ := h x
  refine (ψ.isSmoothForm.contMDiff x).congr_of_eventuallyEq ?_
  filter_upwards [hψ] with y hy
  simp only [hy]

theorem ddbar_locally {x : M} {f : M → ℝ}
    (h : ∀ᶠ y in 𝓝 x, ContMDiffAt J 𝓘(ℝ) ∞ f y) :
    ∃ η : SmoothForm J M ℝ 1,
      ∀ᶠ y in 𝓝 x, (∀ v : E, η.val y ![v] = -(derivReal E f y (I • v) : ℝ)) ∧
      mextDeriv η.val y = (2 : ℝ) • ddbarForm E f y := by
  obtain ⟨g,hg,he⟩ := extend_germ h
  obtain ⟨η,hη,hd⟩ := exists_real_dC hg
  refine ⟨η,?_⟩
  filter_upwards [he.eventuallyEq_nhds] with y hy
  refine ⟨fun v ↦ ?_,?_⟩
  · rw [hη]
    exact congrArg Neg.neg (congrArg (fun l ↦ l (I • v)) (hy.mvfderiv_eq (I:=J)))
  · rw [hd,Pi.smul_apply,ddbarForm_congr_of_eventuallyEq hy]

end ComplexGeometry.SurfaceAnalysis.Potentials
