module

public import ComplexGeometry.Sheaf.Period.Rational.TwistedCech
import ComplexGeometry.Sheaf.Period.Rational.PairIndependence
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic

/-!
# Independence of rational Čech pairs in algebraic dimension zero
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
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {ι : Type} {U : ι → Opens X}

theorem rationalCechClass_mem_range [T2Space X] [ParacompactSpace X] (hu : iSup U = ⊤)
    {x : A (GX (TopCat.of X) ℚ) U 1} (hx : d (GX (TopCat.of X) ℚ) U 1 x = 0) :
    ∃ v, rationalToHolomorphic E X 1 v = rationalCechClass E hu x hx := by
  let s := SingularEdge.toSingular (X := TopCat.of X) hu ℚ 1 (cl x hx)
  refine ⟨(rationalCohomologyEquiv X 1).symm s,?_⟩
  change singularToHolomorphic E X (Rat.castHom ℂ).toAddMonoidHom 1
    (rationalCohomologyEquiv X 1 ((rationalCohomologyEquiv X 1).symm s)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact singularToHolomorphic_cover E X (Rat.castHom ℂ).toAddMonoidHom hu (cl x hx)

variable [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [IsManifold 𝓘(ℂ,E) ∞ X]

/-- Real independence suffices for complex independence of a rational
pair on a compact manifold of algebraic dimension zero. -/
theorem linearIndependent_complex_rationalCechClass (ha : algebraicDimension E X = 0)
    (hu : iSup U = ⊤) {x y : A (GX (TopCat.of X) ℚ) U 1}
    (hx : d (GX (TopCat.of X) ℚ) U 1 x = 0) (hy : d (GX (TopCat.of X) ℚ) U 1 y = 0)
    (h : LinearIndependent ℝ ![rationalCechClass E hu x hx,rationalCechClass E hu y hy]) :
    LinearIndependent ℂ ![rationalCechClass E hu x hx,rationalCechClass E hu y hy] := by
  obtain ⟨v,hv⟩ := rationalCechClass_mem_range (E := E) hu hx
  obtain ⟨w,hw⟩ := rationalCechClass_mem_range (E := E) hu hy
  rw [← hv,← hw] at h ⊢
  have hi : LinearIndependent ℚ ![v,w] := by
    obtain ⟨hn,he⟩ := linearIndependent_fin2.mp h
    refine linearIndependent_fin2.mpr ⟨fun hz ↦ hn ?_,fun a e ↦ he (a : ℝ) ?_⟩
    · change w = 0 at hz
      exact hz ▸ (map_zero (rationalToHolomorphic E X 1))
    · change a • w = v at e
      change ((a : ℝ) : ℂ) • rationalToHolomorphic E X 1 w = rationalToHolomorphic E X 1 v
      rw [Complex.ofReal_ratCast,← moduleCohomology_rat_smul,← map_smul,e]
  convert linearIndependent_pair_rationalToHolomorphic ha hi using 1
  funext i
  fin_cases i <;> rfl

end ComplexGeometry
