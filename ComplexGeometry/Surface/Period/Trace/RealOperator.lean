module

public import ComplexGeometry.Surface.Period.Trace.Charts
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import ComplexGeometry.Surface.Period.Trace.Operator
public import Mathlib.Algebra.Module.LinearMap.Index
public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Section
import ComplexGeometry.Surface.Period.Trace.Weight

/-!
# The operator in the real model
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

open ContMDiffSection

local notation "Ry" => C^∞⟮J₄, M; ℝ⟯
local notation "Sy" => Cₛ^∞⟮J₄; ℝ, Bundle.Trivial M ℝ⟯

omit [CompactSpace M] in
theorem real_operator (h : finrank ℂ E = 2)
    (hspan : ∀ x, ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (values v i x) = 0) → l = 0) :
    letI := realCharts M h
    letI : IsManifold J₄ ∞ M := realCharts_smooth (M:=M) h
    ∃ (D : Sy →ₗ[ℝ] Sy)
      (hD : D ∈ differentialOperators ℝ Ry Sy Sy 2)
      (a : (x : M) → (TangentSpace J₄ x →L[ℝ] ℝ) → ℝ),
      D.index = (scalarOp v).index ∧
      (∀ x ξ, ξ ≠ 0 → 0 < a x ξ) ∧
      ∀ x ξ, sectionPrincipalSymbol J₄ (x:=x) BoundarylessManifold.isInteriorPoint
        (⟨D,hD⟩ : differentialOperators ℝ Ry Sy Sy 2) ξ = (-a x ξ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
  let := realCharts M h
  let : IsManifold J₄ ∞ M := realCharts_smooth (M:=M) h
  let φ : Diffeomorph J₄ J M M ∞ := rechart (M:=M) h
  let a (x : M) (ξ : TangentSpace J₄ x →L[ℝ] ℝ) :=
    weight v φ (y:=x) BoundarylessManifold.isInteriorPoint ξ
  refine ⟨scalarSection v φ,section_differential v φ,a,scalarSection_index v φ,?_,?_⟩
  · intro x ξ hξ
    exact weight_pos v φ (y:=x) BoundarylessManifold.isInteriorPoint ξ hspan hξ
  · intro x ξ
    exact symbol_eq_smul v φ (y:=x) BoundarylessManifold.isInteriorPoint ξ

end ComplexGeometry.SurfaceAnalysis.Potentials
