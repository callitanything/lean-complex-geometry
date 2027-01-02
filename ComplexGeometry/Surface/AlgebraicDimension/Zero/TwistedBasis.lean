module

public import ComplexGeometry.Sheaf.Period.Rational.TwistedCech
import ComplexGeometry.Sheaf.Period.Rational.CupRepresentatives
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Topology.Cohomology.Cech.CupTransition
public import ComplexGeometry.Topology.Cohomology.Rational.Cup
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Topology.Cohomology.Cech.CupCechClass

/-!
# A holomorphic basis with two lifts for the same triangular transition
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory TopologicalSpace ANNS.ChapterII
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open ANNS.Integral.SimplicialCochains Singular Module

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

/-- The two Čech representatives use a common cover and both have lifts
for the upper triangular transition associated to the first one. -/
theorem exists_twisted_cech_basis (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    {v : Fin 2 → RationalCohomology X 1} (hv : LinearIndependent ℚ v)
    (hc : rationalCup X 1 1 (v 0) (v 1) = 0) :
    ∃ (U : X → Opens X) (hU : iSup U = ⊤) (x y : A (GX (TopCat.of X) ℚ) U 1)
      (hx : d (GX (TopCat.of X) ℚ) U 1 x = 0) (hy : d (GX (TopCat.of X) ℚ) U 1 y = 0),
      LinearIndependent ℂ ![rationalCechClass E hU x hx, rationalCechClass E hU y hy] ∧
      Submodule.span ℂ (range ![rationalCechClass E hU x hx, rationalCechClass E hU y hy]) = ⊤ ∧
      (∃ c, IsTwistedLift x x c) ∧ ∃ c, IsTwistedLift x y c := by
  let := ChartedSpace.locallyPathConnectedSpace E X
  obtain ⟨z,w,hi,_,hw⟩ := exists_spanning_cocycles_of_rationalCup_zero ha hq hv hc
  obtain ⟨U,hU,hcU⟩ := exists_contractible_coordinate_cover E X
  obtain ⟨x,y,hx,hy,hex,hey,hxy⟩ := exists_twistedLift_of_primitive
    (X := TopCat.of X) (U := U) (z 0) (z 1) w hw hU hcU
  let g (i : Fin 2) := singularToHolomorphic E X (Rat.castHom ℂ).toAddMonoidHom 1
      (ordinaryClass (TopCat.of X) ℚ 1 (z i))
  have he : ![rationalCechClass E hU x hx, rationalCechClass E hU y hy] = -g := by
    funext i
    fin_cases i
    · exact rationalCechClass_eq_neg hU x hx (z 0) hex
    · exact rationalCechClass_eq_neg hU y hy (z 1) hey
  have hb : LinearIndependent ℂ ![rationalCechClass E hU x hx, rationalCechClass E hU y hy] :=
    he.symm ▸ (show LinearIndependent ℂ (-g) from hi.neg)
  let : FiniteDimensional ℂ (holomorphicCohomology E X 1) :=
    (isCoherent_structureSheaf (E := E) (M := X)).finiteDimensional_cohomology 1
  exact ⟨U,hU,x,y,hx,hy,hb,hb.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hq]),
    exists_twistedLift_self hx,hxy⟩

end ComplexGeometry
