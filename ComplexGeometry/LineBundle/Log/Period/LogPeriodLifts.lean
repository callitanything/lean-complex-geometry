module

import ComplexGeometry.LineBundle.Log.Section.SectionLogComparison
public import ComplexGeometry.LineBundle.Log.Section.SectionLogWinding
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
public import ComplexGeometry.LineBundle.Log.LogClass

/-!
# Holomorphic extensions of rational combinations of logarithm classes

A rational combination has a preferred lift once logarithms of the
transition functions have been chosen. Diagonal nonzero periods on a
spanning family suffice to write down the coefficients.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Singular

variable {E J : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {ι : J → Type*}
  {L : ∀ i, LineCocycle E M (ι i)} {s : ∀ i, (L i).sections} {V : Opens M}
variable [T2Space V] [ParacompactSpace V]
  {c : ∀ i, (L i).LogAtlas} (a : ∀ i, (c i).SectionLogs (s i).val V)

namespace LogAtlas.SectionLogs

theorem rationalToHolomorphic_singularClass {κ : Type*} {A : LineCocycle E M κ}
    {f : M → ℂ} {d : A.LogAtlas} (b : d.SectionLogs f V) :
    rationalToHolomorphic E V 1 (withRationalCoefficients V 1 b.singularClass) =
      holomorphicCohomologyPullback (contMDiff_subtypeVal (U := V)) 1 d.holomorphicClass := by
  rw [rationalToHolomorphic_integral]
  exact b.singularToHolomorphic_singularClass

variable [Fintype J]

theorem rationalToHolomorphic_sum (q : J → ℚ) :
    rationalToHolomorphic E V 1
        (∑ i, q i • withRationalCoefficients V 1 (a i).singularClass) =
      holomorphicCohomologyPullback (contMDiff_subtypeVal (U := V)) 1
        (∑ i, (q i : ℂ) • (c i).holomorphicClass) := by
  classical
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, moduleCohomology_rat_smul, map_smul]
  rw [rationalToHolomorphic_singularClass]

theorem exists_lift_of_diagonal (u : J → FirstHomology V)
    (hn : ∀ i, (a i).periods (u i) ≠ 0)
    (hz : ∀ i j, i ≠ j → (a i).periods (u j) = 0)
    (hu : Submodule.span ℚ (Set.range fun i ↦ IntegralHomology.toRational V 1 (u i)) = ⊤)
    (x : RationalCohomology V 1) :
    ∃ q : J → ℚ, rationalToHolomorphic E V 1 x =
      holomorphicCohomologyPullback (contMDiff_subtypeVal (U := V)) 1
        (∑ i, (q i : ℂ) • (c i).holomorphicClass) := by
  classical
  let q : J → ℚ := fun i ↦
    (TopCat.singularCohomologyDualEquiv (TopCat.of V) (k := ℚ) 1 x)
      (IntegralHomology.toRational V 1 (u i)) / ((a i).periods (u i) : ℚ)
  refine ⟨q, ?_⟩
  have h : x = ∑ i, q i • withRationalCoefficients V 1 (a i).singularClass := by
    exact expansion_of_diagonal_periods (fun i ↦ (a i).singularClass) u hn hz hu x
  rw [h, rationalToHolomorphic_sum]

end LogAtlas.SectionLogs

end ComplexGeometry.LineCocycle
