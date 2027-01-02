module

import ComplexGeometry.Surface.Normalization.ConnectedNormalization
public import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorCurveDegree
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Curve.Normalization.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Curve.Degree.DegreeReparametrization
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.LineBundle.Section.FiniteMultiplicity
import ComplexGeometry.Surface.Normalization.Branch.BranchTransport
import ComplexGeometry.Surface.Resolution.SingularSupport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup

/-!
# Normalization of a compact irreducible curve on a possibly noncompact surface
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
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] (d : finrank ℂ E = 2)

/-- A compact connected smooth model, with its finite map to the surface. -/
structure CompactNormalization (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (S : Set X) where
  Source : Type
  [topology : TopologicalSpace Source]
  [charts : ChartedSpace ℂ Source]
  [manifold : IsManifold 𝓘(ℂ) ∞ Source]
  [hausdorff : T2Space Source]
  [compact : CompactSpace Source]
  [connected : ConnectedSpace Source]
  map : Source → X
  isNormalization : IsCurveNormalization E S map

attribute [instance] CompactNormalization.topology CompactNormalization.charts
  CompactNormalization.manifold CompactNormalization.hausdorff
  CompactNormalization.compact CompactNormalization.connected

include d in
theorem IsAnalyticHypersurface.nonempty_compactNormalization (h : IsAnalyticHypersurface E S)
    (hk : IsCompact S) (hc : IsIrreducibleAnalyticSubset E S) :
    Nonempty (CompactNormalization E S) := by
  obtain ⟨L,s,hr⟩ := h.exists_reduced_section
  have he : {x | s.val x = 0} = S := Set.ext (fun x ↦ hr.eq_zero_iff x)
  subst S
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [d,finrank_prod])
  have hf := finite_nonsmoothSupport_on (s := s) e hk
    (fun x _ ↦ multiplicityAt_ne_top_of_dense hr.dense_nonzero x)
  obtain ⟨R⟩ := nonempty_curveResolution_of_finite d hr.dense_nonzero
    (hf.subset fun _ hx ↦ ⟨Classical.byContradiction fun hn ↦ hx (fun h ↦ (hn h).elim),hx⟩)
  have hn := R.isCurveNormalization
  have hb := (hn.connectedSpace_iff_irreducible d h).mpr hc
  have hh : CompactSpace R.Curve := by
    apply isCompact_univ_iff.mp
    have hp := hn.proper.isCompact_preimage hk
    rwa [← hn.range_eq,preimage_range] at hp
  exact ⟨{ Source := R.Curve, map := R.normalization, isNormalization := hn }⟩

namespace CompactNormalization

variable (C : CompactNormalization E S) {Y : Type}
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y]
  [CompactSpace Y] [ConnectedSpace Y] {p : Y → X}

include d in
theorem degree_eq (h : IsAnalyticHypersurface E S) (hp : IsCurveNormalization E S p)
    (K : LineCocycle E X κ) :
    K.degreeOnCurve C.isNormalization.holomorphic = K.degreeOnCurve hp.holomorphic := by
  obtain ⟨e,rfl,_⟩ := C.isNormalization.existsUnique_equiv_of_analytic hp h d
  exact (K.degreeOnCurve_comp_equiv C.isNormalization.holomorphic e).symm

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] in
theorem holomorphic : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ C.map := C.isNormalization.holomorphic

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] in
theorem mem (y : C.Source) : C.map y ∈ S := C.isNormalization.mem y

include d in
theorem divisorDegree_eq (h : IsAnalyticHypersurface E S) (hp : IsCurveNormalization E S p)
    {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
    (F : DivisorFrames s A) (hz : ∀ x ∈ S, s.val x = 0) :
    F.degreeOnCurve C.holomorphic (fun y ↦ hz _ (C.mem y)) =
      F.degreeOnCurve hp.holomorphic (fun y ↦ hz _ (hp.mem y)) := by
  obtain ⟨e,rfl,_⟩ := C.isNormalization.existsUnique_equiv_of_analytic hp h d
  exact (F.degreeOnCurve_comp_equiv C.holomorphic (fun y ↦ hz _ (C.mem y)) e).symm

end CompactNormalization

end ComplexGeometry
