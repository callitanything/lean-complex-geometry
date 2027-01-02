module

import ComplexGeometry.Surface.Normalization.ConnectedNormalization
import ComplexGeometry.Surface.Normalization.SmoothNormalization
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Curve.Normalization.Basic
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Surface.Exceptional.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Curve.Topology.CurveBetti
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Surface.Normalization.Euler
import ComplexGeometry.Surface.Normalization.Genus
import ComplexGeometry.Surface.Resolution.ResolutionCurve

/-!
# Nonnegativity and the zero case for the arithmetic genus of an irreducible curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle RiemannSphere
open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  {ι : Type*} {L : LineCocycle E X ι} {s : L.sections} {S : Set X}
  (d : finrank ℂ E = 2) (hr : L.IsReducedSection s S) (hc : IsIrreducibleAnalyticSubset E S)

namespace LineCocycle.IsReducedSection

include d hr hc

theorem exists_connected_normalization :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (i : B → X),
      IsCurveNormalization E S i := by
  obtain ⟨R⟩ := nonempty_curveResolution d hr.dense_nonzero
  have he : {y | s.val y = 0} = S := Set.ext (fun y ↦ hr.eq_zero_iff y)
  subst S
  have hb := (R.isCurveNormalization.connectedSpace_iff_irreducible d
    hr.isAnalyticHypersurface).mpr hc
  exact ⟨R.Curve,R.curveTopology,R.curveCharts,R.curveManifold,R.curveHausdorff,
    R.curveCompact,hb,R.normalization,R.isCurveNormalization⟩

theorem arithmeticGenus_nonneg_of_irreducible : 0 ≤ arithmeticGenus s := by
  obtain ⟨B,_,_,_,_,_,_,_,h⟩ := hr.exists_connected_normalization d hc
  exact (Int.natCast_nonneg _).trans (h.curveGenus_le_arithmeticGenus d hr)

theorem arithmeticGenus_eq_zero_iff_rational :
    arithmeticGenus s = 0 ↔
      ∃ j : RiemannSphere → X, IsEmbeddedRationalCurve E j ∧ range j = S := by
  constructor
  · obtain ⟨B,_,_,_,_,_,_,_,h⟩ := hr.exists_connected_normalization d hc
    exact h.exists_embeddedRationalCurve_of_arithmeticGenus_eq_zero d hr
  · rintro ⟨j,hj,rfl⟩
    let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
    refine (hj.isCurveNormalization.arithmeticGenus_eq_zero_iff d hr).mpr ⟨?_,?_⟩
    · exact (curveGenus_eq_zero_iff_sphere RiemannSphere).mpr ⟨Diffeomorph.refl _ _ _⟩
    · exact isSmoothHypersurface_of_closedEmbedding e hj.holomorphic
        (hj.holomorphic.continuous.isClosedEmbedding hj.embedding.injective) hj.immersion

end LineCocycle.IsReducedSection

end ComplexGeometry
