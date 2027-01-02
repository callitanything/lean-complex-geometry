module
import ComplexGeometry.Surface.Classification.Table.ClassVIINumerics
import ComplexGeometry.Surface.Intersection.Pairing.RationalVanishing
import ComplexGeometry.Surface.AlgebraicDimension.Zero.NumericalTwist
public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations
import ComplexGeometry.LineBundle.Meromorphic.AlgebraicDimensionZero
import ComplexGeometry.LineBundle.Section.Compact
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Surface.Divisor.Cohomology.TwistCohomology
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Cohomology of nonnegative powers of an effective line
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections}

/-- Every nonnegative power of an effective line has one-dimensional spaces
of sections and first cohomology on this surface. -/
theorem finrank_power_sections_and_cohomology_one_of_classVII
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0)
    (hb : bettiNumber X 2 = 0) (hs : s ≠ 0) (j : ℕ) :
    finrank ℂ (F.power j).sections = 1 ∧ finrank ℂ ((F.power j).cohomology 1) = 1 := by
  let P := F.power j
  let t : P.sections := F.powSection s j
  have ht : t ≠ 0 := powSection_ne_zero hs j
  have hsec : finrank ℂ P.sections = 1 := by
    have hle := P.finrank_sections_le_one_of_algebraicDimension_zero ha
    let : FiniteDimensional ℂ P.sections := P.finiteDimensional_sections
    have hpos : 0 < finrank ℂ P.sections := finrank_pos_iff.mpr (nontrivial_of_ne t 0 ht)
    omega
  let K := trivial E X
  have hK0 : finrank ℂ K.sections = 1 := (isTrivial_trivial E X).finrank_eq_one
  let e := moduleCohomologyEquiv 2 (trivialModuleIso E X)
  have hK2 : finrank ℂ (K.cohomology 2) = 0 := by
    rw [e.finrank_eq]
    exact hVII.irregularity_and_euler.2.1
  let : FiniteDimensional ℂ (K.cohomology 2) := K.finiteDimensional_cohomology 2
  have hK2sub : Subsingleton (K.cohomology 2) := finrank_zero_iff.mp hK2
  have hP2sub : Subsingleton (P.cohomology 2) := by
    apply subsingleton_cohomology_two_of_twist hVII.1.dimension (P.dense_nonzero ht)
      (K := K) (A := P) _ hK2sub
    simp [K, picardClass_trivial]
  have hP2 : finrank ℂ (P.cohomology 2) = 0 := by
    let := hP2sub
    exact finrank_zero_of_subsingleton
  have hself : P.intersectionNumber hVII.1.dimension P = 0 :=
    P.intersectionNumber_eq_zero_of_rationalFirstChern_eq_zero
      (P.rationalFirstChern_eq_zero_of_bettiNumber_eq_zero hb) hVII.1.dimension P
  have hcomp : P.picardClass * K.picardClass = P.picardClass := by simp [K, picardClass_trivial]
  have hthree := three_terms_of_nonneg hVII.1.dimension ha ht hself.ge hcomp
  have hK1 : finrank ℂ (K.cohomology 1) = 1 := by
    rw [(moduleCohomologyEquiv 1 (trivialModuleIso E X)).finrank_eq]
    exact hVII.irregularity_and_euler.1
  rw [hsec,hP2,hK0,hK1,hK2] at hthree
  refine ⟨hsec, ?_⟩
  change finrank ℂ (P.cohomology 1) = 1
  omega

end ComplexGeometry.LineCocycle
