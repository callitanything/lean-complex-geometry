module
import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveBoundary
import ComplexGeometry.Divisor.Reduced.ReducedDivision
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.Normalization.CompactNormalization
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Killing first cohomology by a normal power
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module CategoryTheory
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections} {S : Set X}

/-- A trivial positive power of the normal bundle makes multiplication by that
power zero on first cohomology. -/
theorem IsReducedSection.first_cohomology_power_map_eq_zero
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0)
    (hb : bettiNumber X 2 = 0) (hs : s ≠ 0) (hr : F.IsReducedSection s S)
    (hsm : IsSmoothHypersurface ℂ E S) (hS : S.Nonempty) (Y : CompactNormalization E S)
    (r : ℕ) (hpos : 0 < r) (htriv : ((F.pullback Y.holomorphic).power r).IsTrivial) :
    moduleCohomologyMap 1 ((F.power r).sectionsEquivHom (F.powSection s r)).moduleMap = 0 := by
  let K := F.power r
  let t : K.sections := F.powSection s r
  have hdiv : DividesSection s t := by
    apply hr.dividesSection_iff.mpr
    intro x hx
    change s.val x ^ r = 0
    rw [(hr.eq_zero_iff x).mpr hx, zero_pow hpos.ne']
  obtain ⟨a,hsect⟩ := hdiv
  let b : (trivial E X).Hom (F.homLine K) := (F.homLine K).sectionsEquivHom a
  have hm : (contractSection s K).comp b = K.sectionsEquivHom t := by
    apply Subtype.ext
    funext x
    have hh := congrArg (fun u : K.sections ↦ u.val x) hsect
    rw [Hom.comp_apply, contractSection_apply]
    change s.val x * a.val x = t.val x
    simpa only [Hom.mapSections_apply, mul_comm] using hh
  have hz := hr.first_cohomology_map_eq_zero_of_normal_power hVII ha hb hs hsm hS Y r hpos htriv
  ext x
  change moduleCohomologyMap 1 (K.sectionsEquivHom t).moduleMap x = 0
  rw [← hm, Hom.moduleMap_comp, moduleCohomologyMap_comp, hz, LinearMap.zero_apply]

end ComplexGeometry.LineCocycle
