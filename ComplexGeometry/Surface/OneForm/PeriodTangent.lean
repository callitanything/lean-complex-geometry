module

import ComplexGeometry.Surface.OneForm.PeriodWedgeCurve
import ComplexGeometry.Surface.Fibration.Ramification.GeneralType
public import ComplexGeometry.Manifold.OneForm.Period.LatticePrimitives
public import ComplexGeometry.Surface.Classification.GeneralType
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.OneForm.Wedge

/-!
# The tangent intersection bound for dependent period differentials
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LatticePrimitives

open Module

variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {L : Submodule ℤ (J → ℂ)}
  (D : LatticePrimitives E X L)
  [Fintype J] [DiscreteTopology L]
  [FiniteDimensional ℂ E] [T2Space X] [ConnectedSpace X] [CompactSpace X]
  [IsZLattice ℝ L]

/-- With one vanishing row, the estimate is positive as soon as
two independent period coordinates are present. -/
theorem exists_tangent_test_of_wedge_zero
    (e : Basis (Fin 2) ℂ E) (hi : LinearIndependent ℂ D.forms)
    (i : J) (hz : ∀ j, holomorphicOneForms.wedge e (D.forms i) (D.forms j) = 0)
    (hm : IsMinimalSurface E X) (h : IsSurfaceOfGeneralType E X) :
    ∃ (ι : Type) (T : LineCocycle E X ι) (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y),
      (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ T.factor (T.indexAt x) (T.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧
      4 * (Fintype.card J : ℤ) - 4 ≤ T.intersectionNumber hm.dimension (T.homLine ((canonicalLine E X).power (-1 : ℤ))) := by
  obtain ⟨C,t,c,hc,hT,hK,hC,hn,p,hp,hs,_,_,hg,_⟩ :=
    D.exists_period_curve_of_wedge_zero e hi i hz
  have hpos : 0 < curveGenus C := lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨i⟩) hg
  obtain ⟨ι,T,V,hV,hf,ht,_⟩ := hm.exists_generalType_fibration_test hp hs h hpos
  exact ⟨ι,T,V,hV,hf,le_trans (by omega) ht⟩

end ComplexGeometry.LatticePrimitives
