module
import ComplexGeometry.Surface.Classification.Table.ClassVIINumerics
import ComplexGeometry.Sheaf.Period.Rational.FullPeriods
import ComplexGeometry.Sheaf.Cohomology.DegreeOne.FirstCechRepresentative
import ComplexGeometry.LineBundle.Exponential.Power
public import ComplexGeometry.LineBundle.Exponential.Class
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
public import ComplexGeometry.Surface.Classification.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# A common integral period for the line bundles of a class VII surface
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
namespace ComplexGeometry

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- A single integral Čech cocycle and one positive power describe all Picard classes. -/
theorem IsClassVII.exists_common_integral_period (hVII : IsClassVII E X)
    (hb : bettiNumber X 2 = 0) :
    ∃ (b : Hs (GX (TopCat.of X) ℤ) 1)
      (U : X → Opens X) (_ : ∀ x, x ∈ U x) (hu : iSup U = ⊤)
      (z : A (GX (TopCat.of X) ℤ) U 1) (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0)
      (m : ℕ), 0 < m ∧ kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz) = b ∧
      integralHolomorphicClass E X 1 b ≠ 0 ∧
      ∀ a : PicardGroup E X, ∃ c : ℂ,
        PicardGroup.exponentialClass (c • integralHolomorphicClass E X 1 b) = a ^ m := by
  have hb₁ : ((1 : ℕ) : ℕ∞) ≤ firstBettiNumber X := by rw [hVII.2.2]; norm_num
  obtain ⟨v,hv⟩ := exists_independent_integral_periods E hb₁
  let b := v 0
  have hn : integralHolomorphicClass E X 1 b ≠ 0 := hv.ne_zero 0
  have hq := hVII.irregularity_and_euler.1
  have hspan := (finrank_eq_one_iff_of_ne_zero' _ hn).mp hq
  obtain ⟨U,hU,hu,z,hz,hrep⟩ := exists_centered_cech_one (GX (TopCat.of X) ℤ) b
  obtain ⟨m,hm,hpow⟩ := PicardGroup.exists_uniform_exponential_power (E := E) (X := X) hb
  refine ⟨b,U,hU,hu,z,hz,m,hm,hrep,hn,?_⟩
  intro a
  obtain ⟨w,hw⟩ := hpow a
  obtain ⟨c,hc⟩ := hspan w
  exact ⟨c,hc.symm ▸ hw⟩

end ComplexGeometry
