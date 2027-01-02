module

public import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
public import ComplexGeometry.Divisor.Multiplicity.MaximalVanishing
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorDegree
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.AnalyticSet.Component.ContainedComponents
public import ComplexGeometry.Divisor.Residual.ResidualComponent
public import ComplexGeometry.Divisor.Residual.ResidualDegree
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# Intersection bound for a maximal vanishing subdivisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))
  [T2Space X] (d : finrank ℂ E = 2)
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  (H : IsDivisorLine s A) {u : moduleCohomology A 0}

/-- A residual component as a component of the entire divisor. -/
def residualComponent (he : b.mapSections a = s) (j : ↥(divisorComponents b)) :
    ↥(divisorComponents s) :=
  ⟨j.val,((D.hypersurface.mem_components_iff_of_subset (D.residual he).hypersurface
    (fun _ hx ↦ zero_of_residual he hx)).mp j.property).1⟩

/-- After maximal division the line of the divided-out equation maps
nontrivially into the given line on each remaining component. -/
theorem residual_degree_le (h : IsMaximalVanishing s u a b)
    (j : ↥(divisorComponents b)) :
    K.degreeOnCurve ((D.residual h.factor).normalization j d).holomorphic ≤
      D.multidegree d H (D.residualComponent h.factor j) := by
  let Y := (D.residual h.factor).normalization j d
  have hby (y : Y.Source) : b.val (Y.map y) = 0 := component_zero j (Y.mem y)
  have hn := h.residualHom_ne_zero H.frames D.dense
    ((D.residual h.factor).component j).isReduced_reducedSection j.property.1.1.nonempty
    Y.holomorphic Y.isNormalization.range_eq hby
  rw [D.multidegree_eq _ d H H.frames Y.isNormalization]
  exact h.vanishes.degree_le_of_residualHom_ne_zero H.frames h.factor D.dense
    Y.holomorphic hby hn

/-- Numerical bound for the decomposition, also for a compact curve
lying on a noncompact surface. -/
theorem residual_intersection_nonpos (h : IsMaximalVanishing s u a b)
    (hle : ∀ j, D.multidegree d H j ≤ 0) :
    (D.residual h.factor).degree d K ≤ 0 :=
  (D.residual h.factor).degree_nonpos d K fun j ↦
    (D.residual_degree_le d H h j).trans (hle _)

theorem intersectionNumber_nonpos_of_maximal [CompactSpace X]
    (h : IsMaximalVanishing s u a b) (hle : ∀ j, D.multidegree d H j ≤ 0) :
    K.intersectionNumber d (K.homLine L) ≤ 0 := by
  rw [← (D.residual h.factor).degree_eq_intersectionNumber]
  exact D.residual_intersection_nonpos d H h hle

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
