module

public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Geometry.Manifold.Complex.Orientation
public import ComplexGeometry.Surface.Period.Trace.Weight

/-!
# Changing to real charts
-/

@[expose] public noncomputable section

open Complex Module Filter Function Set TopologicalSpace TauCeti
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison

open scoped ContDiff Manifold TauCeti.ComplexManifold Topology

namespace ComplexGeometry.SurfaceAnalysis.Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "J" => 𝓘(ℝ,E)

set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false

variable {U : M → Opens M} {z w : A (holomorphicAdditiveSheaf E M) U 1}
local notation "C" => 𝓘(ℝ,ℂ)
variable [T2Space M]

variable [CompactSpace M] {ι : Type} [Fintype ι] (e : ι → M → E)

local notation "Smooth" => C^∞⟮J, M; ℝ⟯
variable (v : ι → FieldSection E M)

local notation "F₄" => CoordinateSpace 4
local notation "J₄" => 𝓘(ℝ,F₄)

def realModel (h : finrank ℂ E = 2) : Diffeomorph J J₄ E F₄ ∞ :=
  (ContinuousLinearEquiv.ofFinrankEq (show finrank ℝ E = finrank ℝ F₄ from by
    rw [← Module.finrank_mul_finrank ℝ ℂ E,Complex.finrank_real_complex,h]
    norm_num [CoordinateSpace])).toDiffeomorph

variable (h : finrank ℂ E = 2)
variable (M) in
abbrev realCharts : ChartedSpace F₄ M :=
  (realModel h).toHomeomorph.chartedSpaceComp M

omit [T2Space M] [CompactSpace M] in
theorem realCharts_smooth : letI := realCharts M h; IsManifold J₄ ∞ M :=
  (realModel h).isManifold_chartedSpaceComp M

def rechart : letI := realCharts M h; Diffeomorph J₄ J M M ∞ :=
  (realModel h).chartedSpaceCompDiffeomorph M

end ComplexGeometry.SurfaceAnalysis.Potentials
