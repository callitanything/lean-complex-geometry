module
import ComplexGeometry.LineBundle.Morphism.Opposite
public import ComplexGeometry.Divisor.Restriction.CoefficientKernel
public import ComplexGeometry.Divisor.Structure.DivisorEuler
import ComplexGeometry.Curve.Divisor.Section.DivisorUnit
import ComplexGeometry.LineBundle.Cohomology.SerreDuality
import ComplexGeometry.LineBundle.Cohomology.ThreeTermEuler
import ComplexGeometry.LineBundle.Section.Compact
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.PeriodRestriction

/-!
# Cohomological consequences of divisor restriction
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.LineCocycle
open CategoryTheory Opposite
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {ι : Type*} {F : LineCocycle E X ι} (s : F.sections)

omit [T2Space X] [CompactSpace X] in
/-- A connected divisor with injective restriction has no first cohomology in its negative twist. -/
theorem subsingleton_negative_one_of_injective (hs : s ≠ 0)
    (hzero : ∃ x, s.val x = 0)
    (h0 : finrank ℂ (moduleCohomology (divisorStructureModule s) 0) = 1)
    (h1 : Injective (divisorCohomologyMap s 1)) :
    Subsingleton ((F.homLine (trivial E X)).cohomology 1) := by
  let K := trivial E X
  let S := divisorSequence s K
  have hS : S.ShortExact := shortExact_divisorSequence K (dense_nonzero hs)
  have hp : Surjective (moduleCohomologyMap 0 (divisorProjection s K)) := by
    apply surjective_of_ne_zero_of_finrank_eq_one h0
    intro hn
    obtain ⟨x,hx⟩ := hzero
    apply divisorOne_ne_zero s hx
    change moduleCohomologyMap 0 (divisorProjection s K) _ = 0
    rw [hn, LinearMap.zero_apply]
  have hz := (LinearMap.surjective_iff_eq_zero_of_exact (moduleCohomologyMap_exact_δ hS 0)).mp hp
  have hi := (LinearMap.injective_iff_eq_zero_of_exact (moduleCohomologyδ_exact hS 0)).mpr hz
  have hj : Injective (moduleCohomologyMap 1 (divisorProjection s K)) := by
    intro a b hab
    let e := moduleCohomologyEquiv 1 (trivialModuleIso E X)
    apply e.injective
    apply h1
    change moduleCohomologyMap 1 (divisorProjection s K) (e.symm (e a)) =
      moduleCohomologyMap 1 (divisorProjection s K) (e.symm (e b))
    simpa using hab
  constructor
  intro a b
  apply hi
  apply hj
  exact (moduleCohomologyMap_exact hS 1 _).mpr ⟨a, rfl⟩ |>.trans
    ((moduleCohomologyMap_exact hS 1 _).mpr ⟨b, rfl⟩).symm

omit [T2Space X] in
/-- The negative line has no sections if the defining section has a zero. -/
theorem subsingleton_negative_sections (hs : s ≠ 0) (hz : ∃ x, s.val x = 0) :
    Subsingleton ((F.power (-1)).sections) := by
  apply not_nontrivial_iff_subsingleton.mp
  intro h
  let := h
  obtain ⟨t,ht⟩ := exists_ne (0 : (F.power (-1)).sections)
  have htriv : F.IsTrivial := isTrivial_of_opposite hs ht
  have htor : F.IsTorsion := ⟨1, by decide, by simpa using htriv⟩
  obtain ⟨x,hx⟩ := hz
  exact htor.nowhere_zero hs x hx

/-- Vanishing of the negative twist and its adjoint from the exact sequence. -/
theorem negative_and_adjoint_vanish (d : finrank ℂ E = 2)
    (hs : s ≠ 0) (hzero : ∃ x, s.val x = 0)
    (h0 : finrank ℂ (moduleCohomology (divisorStructureModule s) 0) = 1)
    (h1 : Injective (divisorCohomologyMap s 1))
    (hgen : arithmeticGenus s = 1) (hχ : structureEulerChar E X = 0) :
    Subsingleton ((F.power (-1)).cohomology 1) ∧
      Subsingleton (((F.power (-1)).homLine (canonicalLine E X)).sections) := by
  have hn := subsingleton_negative_one_of_injective s hs hzero h0 h1
  have hneg1 : Subsingleton ((F.power (-1)).cohomology 1) := by
    have e := moduleCohomologyEquiv 1 (F.power (-1)).tensorTrivial.moduleIso
    exact e.surjective.subsingleton
  let := subsingleton_negative_sections s hs hzero
  have hχneg : (F.power (-1)).holomorphicEulerChar = 0 := by
    have h := arithmeticGenus_eq_of_ne_zero hs
    rw [hgen,hχ] at h
    omega
  have hhigh : ∀ q, 3 ≤ q → Subsingleton ((F.power (-1)).cohomology q) := by
    intro q hq
    exact (F.power (-1)).subsingleton_cohomology_of_finrank_lt (by omega)
  have hthree := (F.power (-1)).holomorphicEulerChar_three_terms hhigh
  have hzero0 : finrank ℂ (F.power (-1)).sections = 0 := finrank_zero_of_subsingleton
  have hzero1 : finrank ℂ ((F.power (-1)).cohomology 1) = 0 := by
    let := hneg1
    exact finrank_zero_of_subsingleton
  rw [hχneg,hzero0,hzero1] at hthree
  have hdual := (F.power (-1)).finrank_top_cohomology
  rw [d] at hdual
  have hsections : finrank ℂ (((F.power (-1)).homLine (canonicalLine E X)).sections) = 0 := by omega
  let := ((F.power (-1)).homLine (canonicalLine E X)).finiteDimensional_sections
  exact ⟨hneg1, finrank_zero_iff.mp hsections⟩

end ComplexGeometry.LineCocycle
