module

import ComplexGeometry.Algebra.LinearMap.IsotropicDegree
import ComplexGeometry.Surface.Intersection.RankOne.Homology
import ComplexGeometry.Surface.Intersection.Adjoint.Sections
import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.NefOnCurves
import ComplexGeometry.LineBundle.Euler.EulerOperations
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Surface.AlgebraicDimension.ThreeTermFormula
import ComplexGeometry.Surface.Intersection.NegativePower

/-!
# A line of degree one against an isotropic class of canonical degree minus two
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {d : finrank ℂ E = 2} {ι : Type*} {F : LineCocycle E X ι}

theorem exists_intersection_one_of_isotropic (ha : algebraicDimension E X = 2)
    (h₂ : Subsingleton (holomorphicCohomology E X 2)) (hf : F.intersectionNumber d F = 0)
    (hk : (canonicalLine E X).intersectionNumber d F = -2) :
    ∃ A : LineCocycle E X X, F.intersectionNumber d A = 1 := by
  let B := surfacePairing X d
  let k := surfaceIntegralDuality X d (canonicalLine E X).firstChern
  let f := surfaceIntegralDuality X d F.firstChern
  have hu := surjective_surfaceIntegralDuality_firstChern d h₂
  have hc (x : IntegralHomology X 2) : 2 ∣ B x x - B k x := by
    obtain ⟨A,rfl⟩ := hu x
    have he := surfaceRiemannRoch_three_terms_of_algebraicDimension_two d ha A
    rw [intersectionNumber_eq_surfacePairing,intersectionNumber_eq_surfacePairing] at he
    exact ⟨_,he.symm⟩
  rw [intersectionNumber_eq_surfacePairing] at hf hk
  obtain ⟨x,hx⟩ := exists_pairing_one_of_isotropic (surfacePairing_symmetric d)
    (surfacePairing_surjective d) k f hc hf hk
  obtain ⟨A,rfl⟩ := hu x
  exact ⟨A,by rw [intersectionNumber_eq_surfacePairing]; exact hx⟩

theorem IsNefOnCurves.subsingleton_holomorphic_two_of_negative
    (h : F.IsNefOnCurves d) (hk : (canonicalLine E X).intersectionNumber d F < 0)
    (hne : ¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) : Subsingleton (holomorphicCohomology E X 2) := by
  by_contra hs
  let : Nontrivial (holomorphicCohomology E X 2) := not_subsingleton_iff_nontrivial.mp hs
  apply hne
  apply exists_centered_second_excess (L := trivial E X)
  have ht : 0 ≤ F.intersectionNumber d (trivial E X) := by
    simp [intersectionNumber,(isTrivial_trivial E X).eulerClass_eq_zero]
  rw [h.finrank_hom_canonical_zero_of_nonneg hk ht]
  let : FiniteDimensional ℂ (holomorphicCohomology E X 2) :=
    (isCoherent_structureSheaf (E := E) (M := X)).finiteDimensional_cohomology 2
  have hv : 0 < finrank ℂ (holomorphicCohomology E X 2) := Module.finrank_pos
  exact hv.trans_eq (moduleCohomologyEquiv 2 (trivialModuleIso E X)).finrank_eq.symm

end ComplexGeometry.LineCocycle
