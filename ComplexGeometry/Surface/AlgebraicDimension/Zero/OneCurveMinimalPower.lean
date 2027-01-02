module
import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurvePowerMap
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.Normalization.CompactNormalization
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# The first power that kills a cohomology class
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module CategoryTheory
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections} {S : Set X}

/-- Multiplication by a power of a section on cohomology. -/
def powerSectionCohomologyMap (F : LineCocycle E X ι) (s : F.sections) (n q : ℕ) :
    (trivial E X).cohomology q →ₗ[ℂ] (F.power n).cohomology q :=
  moduleCohomologyMap q ((F.power n).sectionsEquivHom (F.powSection s n)).moduleMap

/-- A positive power kills the class while its predecessor does not. -/
theorem IsReducedSection.exists_minimal_power_killing
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0)
    (hb : bettiNumber X 2 = 0) (hs : s ≠ 0) (hr : F.IsReducedSection s S)
    (hsm : IsSmoothHypersurface ℂ E S) (hS : S.Nonempty) (Y : CompactNormalization E S)
    (htor : (F.pullback Y.holomorphic).IsTorsion)
    (u : (trivial E X).cohomology 1) (hu : u ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ powerSectionCohomologyMap F s n 1 u = 0 ∧
      powerSectionCohomologyMap F s (n - 1) 1 u ≠ 0 := by
  classical
  obtain ⟨r,hpos,htriv⟩ := htor
  have hkill : powerSectionCohomologyMap F s r 1 u = 0 := by
    change moduleCohomologyMap 1 ((F.power r).sectionsEquivHom (F.powSection s r)).moduleMap u = 0
    rw [hr.first_cohomology_power_map_eq_zero hVII ha hb hs hsm hS Y r hpos htriv,
      LinearMap.zero_apply]
  have hzero : powerSectionCohomologyMap F s 0 1 u ≠ 0 := by
    let K := F.power 0
    let t := F.powSection s 0
    have ht : ∀ x, t.val x ≠ 0 := by intro x; simp [t]
    let e : (trivial E X).Iso K := ⟨K.sectionsEquivHom t, ht⟩
    have hi := (moduleCohomologyEquiv 1 e.moduleIso).injective
    intro hz
    apply hu
    apply hi
    change powerSectionCohomologyMap F s 0 1 u = _
    rw [hz, map_zero]
  let h : ∃ n, powerSectionCohomologyMap F s n 1 u = 0 := ⟨r,hkill⟩
  let n := Nat.find h
  have hn : powerSectionCohomologyMap F s n 1 u = 0 := Nat.find_spec h
  have hnpos : 0 < n := by
    by_contra hnot
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hnot
    rw [hn0] at hn
    exact hzero hn
  refine ⟨n,hnpos,hn,?_⟩
  exact Nat.find_min h (Nat.sub_lt hnpos (by decide))

end ComplexGeometry.LineCocycle
