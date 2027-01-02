module

import ComplexGeometry.Sheaf.Period.Rational.AlternatingLift
import ComplexGeometry.Sheaf.Period.Rational.CechIndependence
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Comparison.Real.SquareImaginary
public import ComplexGeometry.Sheaf.Period.Rational.TwistedCech
public import ComplexGeometry.Topology.Betti.Basic
public import ComplexGeometry.Topology.Cohomology.Cech.CupTransition
import ComplexGeometry.Sheaf.Coherent.CartanSerre

/-!
# A basis with triangular lifts from the square comparison
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII Singular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] [ConnectedSpace X]

theorem exists_twisted_basis_of_square_comparison
    (ha : algebraicDimension E X = 0)
    (hb : firstBettiNumber X = 3) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (h : HasSquareImaginaryComparison E X) :
    ∃ (U : X → Opens X) (hu : iSup U = ⊤) (x y : A (GX (TopCat.of X) ℚ) U 1)
      (hx : d (GX (TopCat.of X) ℚ) U 1 x = 0) (hy : d (GX (TopCat.of X) ℚ) U 1 y = 0),
      LinearIndependent ℂ ![rationalCechClass E hu x hx,rationalCechClass E hu y hy] ∧
      Submodule.span ℂ (range ![rationalCechClass E hu x hx,rationalCechClass E hu y hy]) = ⊤ ∧
      (∃ c, IsTwistedLift x x c) ∧ ∃ c, IsTwistedLift x y c := by
  obtain ⟨U,hu,x,y,hx,hy,hi,hc⟩ := h.exists_independent_lift hb hq
  have hxy := linearIndependent_complex_rationalCechClass ha hu hx hy hi
  let : FiniteDimensional ℂ (holomorphicCohomology E X 1) :=
    (isCoherent_structureSheaf (E := E) (M := X)).finiteDimensional_cohomology 1
  exact ⟨U,hu,x,y,hx,hy,hxy,hxy.span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin,hq]),exists_twistedLift_self hx,hc⟩

end ComplexGeometry
