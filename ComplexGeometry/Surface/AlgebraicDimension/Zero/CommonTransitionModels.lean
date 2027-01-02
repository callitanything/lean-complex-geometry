module
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.CommonPeriod
public import ComplexGeometry.LineBundle.Exponential.IntegralTransitions
public import ComplexGeometry.Surface.Classification.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Line bundle powers from one integral cocycle
-/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology ANNS.LineClass
namespace ComplexGeometry

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- All line bundle powers share the same locally constant integer transition cocycle. -/
theorem IsClassVII.exists_common_integral_transition_models (hVII : IsClassVII E X)
    (hb : bettiNumber X 2 = 0) :
    ∃ (b : Hs (GX (TopCat.of X) ℤ) 1)
      (U : X → Opens X) (_ : ∀ x, x ∈ U x) (hu : iSup U = ⊤)
      (z : A (GX (TopCat.of X) ℤ) U 1) (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0)
      (m : ℕ), 0 < m ∧ kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz) = b ∧
      integralHolomorphicClass E X 1 b ≠ 0 ∧
      ∀ a : PicardGroup E X, ∃ (c : ℂ) (L : LineCocycle E X X),
        L.picardClass = a ^ m ∧ L.domain = U ∧ L.indexAt = id ∧
        ∀ i j (x : (meet (X := TopCat.of X) U ![i,j] : Opens X)),
          L.factor i j x = (Complex.exp (-c * period)) ^ integralCechTransition z i j x := by
  obtain ⟨b,U,hU,hu,z,hz,m,hm,hrep,hn,hall⟩ := hVII.exists_common_integral_period hb
  refine ⟨b,U,hU,hu,z,hz,m,hm,hrep,hn,?_⟩
  intro a
  obtain ⟨c,hc⟩ := hall a
  obtain ⟨L,hL,hdom,hidx,hfactor⟩ := exists_line_of_scaled_integral_cocycle (E := E) hU hu z hz c
  refine ⟨c,L,?_,hdom,hidx,?_⟩
  · rw [hL,hrep,hc]
  · intro i j x
    rw [hfactor,← Complex.exp_intCast_mul]
    congr 1
    ring

end ComplexGeometry
