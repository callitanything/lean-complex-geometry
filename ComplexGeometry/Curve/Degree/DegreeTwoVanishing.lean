module

import ComplexGeometry.Curve.Degree.DegreeOneGenus
public import ComplexGeometry.Curve.RiemannRoch.Basic
import ComplexGeometry.Curve.Point.Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Sections of degree two through a common point
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [CompactSpace B] [T2Space B] [ConnectedSpace B]
variable {ι : Type*} {L : LineCocycle ℂ B ι} {s t : L.sections} {b : B}

/-- On a curve of positive genus, fixing a zero in degree two leaves
at most one independent section. -/
theorem exists_smul_of_degree_two_vanishing (hg : curveGenus B ≠ 0) (hd : L.degree = 2)
    (hs : s.val b = 0) (ht : t.val b = 0) (hn : s ≠ 0) :
    ∃ c : ℂ, c • s = t := by
  let A := CurveDivisor.line (CurveDivisor.point b)
  let v := CurveDivisor.canonicalSection (CurveDivisor.point b) (CurveDivisor.point_nonneg b)
  have hv : IsPointSection v b := CurveDivisor.isPointSection b
  obtain ⟨f,hf⟩ := (hv.dividesSection_iff s).mpr hs
  obtain ⟨g,hg'⟩ := (hv.dividesSection_iff t).mpr ht
  let T := (contractSection v L).mapSections.restrictScalars ℂ
  have he (a : A.Hom L) : T a = a.mapSections v := by
    change (contractSection v L).mapSections a = _
    ext x
    rw [Hom.mapSections_apply, contractSection_apply, Hom.mapSections_apply, mul_comm]
  have hf' : T f = s := (he f).trans hf
  have hfn : (f : (A.homLine L).sections) ≠ 0 := by
    intro hz
    exact hn (hf'.symm.trans (by rw [hz,map_zero]))
  let := (A.homLine L).finiteDimensional_sections
  have : Nontrivial (A.homLine L).sections := ⟨f,0,hfn⟩
  have hdim : finrank ℂ (A.homLine L).sections = 1 := by
    refine le_antisymm (le_of_not_gt fun h ↦ hg (genus_eq_zero_of_degree_one ?_ h))
      (finrank_pos : 0 < finrank ℂ (A.homLine L).sections)
    rw [degree_homLine,hd,show A.degree = 1 from hv.degree_eq_one]
    decide
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hfn).mp hdim g
  refine ⟨c, ?_⟩
  rw [← hf', ← map_smul, hc, he, hg']

end ComplexGeometry.LineCocycle
