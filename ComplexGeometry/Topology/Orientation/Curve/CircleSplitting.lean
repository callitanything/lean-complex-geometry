module

public import Mathlib.Algebra.CharZero.Defs
public import ComplexGeometry.Topology.Homology.MayerVietoris.MayerVietorisLoop
public import ComplexGeometry.Topology.Orientation.Curve.CircleArcs
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz

/-!
# The Mayer–Vietoris boundary of one positive turn

The first open set omits the north pole, so the lower arc contributes
the boundary of the split cycle.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology Metric TauCeti

namespace ComplexGeometry

theorem hurewicz_trans_comm {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) (q : Path y x) :
    (hurewicz x (.of (.mk (p.trans q)))).toAdd = (hurewicz y (.of (.mk (q.trans p)))).toAdd := by
  apply (Singular.firstHomologyEquivCycles X).injective
  apply Subtype.ext
  rw [hurewicz_edge, hurewicz_edge]
  change Singular.edge (p.trans q).toContinuousMap = Singular.edge (q.trans p).toContinuousMap
  rw [Singular.edge_trans, Singular.edge_trans, add_comm]

namespace Singular

abbrev equatorialArcs : Set Circle := {northPole}ᶜ ∩ {-northPole}ᶜ

theorem one_mem_equatorialArcs : 1 ∈ equatorialArcs := by
  constructor
  · exact fun h ↦ lowerArc_ne 1 (lowerArc.target.trans h)
  · exact fun h ↦ upperArc_ne 0 (upperArc.source.trans h)

theorem neg_one_mem_equatorialArcs : -1 ∈ equatorialArcs := by
  constructor
  · exact fun h ↦ lowerArc_ne 0 (lowerArc.source.trans h)
  · exact fun h ↦ upperArc_ne 1 (upperArc.target.trans h)

/-- For this order of the two sets the boundary of a positive turn is
the class of one minus that of minus one. -/
theorem mayerVietorisδ_expLoop :
    TopCat.mayerVietorisδ integerCoefficients.{0} (X := TopCat.of Circle)
        isOpen_compl_singleton isOpen_compl_singleton
        (compl_singleton_union_compl_singleton_neg (E := ℂ) one_ne_zero northPole) 1 0 rfl
        (hurewicz 1 (.of (.mk Circle.expLoop))).toAdd =
      singularHomology₀Section integerCoefficients.{0} (X := TopCat.of equatorialArcs)
          ⟨1, one_mem_equatorialArcs⟩ (ULift.up 1) -
        singularHomology₀Section integerCoefficients.{0} (X := TopCat.of equatorialArcs)
          ⟨-1, neg_one_mem_equatorialArcs⟩ (ULift.up 1) := by
  rw [expLoop_eq_upperArc_trans_lowerArc, hurewicz_trans_comm]
  exact mayerVietorisδ_hurewicz_trans isOpen_compl_singleton isOpen_compl_singleton
    _ neg_one_mem_equatorialArcs one_mem_equatorialArcs lowerArc upperArc
    lowerArc_ne upperArc_ne

end Singular

end ComplexGeometry
