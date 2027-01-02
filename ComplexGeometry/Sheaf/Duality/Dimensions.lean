module

public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.LineBundle.Section.Trivial
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.LocalRank
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.Presentation
import ComplexGeometry.Sheaf.Comparison.ANNS.LineBundles
import ComplexGeometry.Sheaf.Duality.Groups.Equivalence
import ComplexGeometry.Sheaf.Duality.Groups.Excess
import ComplexGeometry.Sheaf.Duality.Groups.Sections

/-!
# Numerical Serre duality and vanishing above the dimension
-/

@[expose] public section

open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite
open scoped ContDiff Manifold
open ComplexGeometry.ANNSComparison
noncomputable section
namespace ComplexGeometry.SerreDuality

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable {ι : Type*} (L : LineCocycle E M ι)
open Module LineCocycle

variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
variable [T2Space M] [CompactSpace M]

include e

set_option backward.isDefEq.respectTransparency false in
/-- Serre duality for a holomorphic line bundle, at the level of complex dimensions. -/
theorem dual_line {q l : ℕ} (h : q+l=n) :
    finrank ℂ (L.cohomology q) =
      finrank ℂ ((L.homLine (canonicalLine E M)).cohomology l) :=
  (groupComparison E M e L.moduleSheaf q).symm.finrank_eq.trans <|
    (comparison_abstract (ComplexGeometry.ANNSComparison.pure E M e) (bundleIso E M e L) h).trans
      (groupDualLine E M e L l).finrank_eq

set_option backward.isDefEq.respectTransparency false in
/-- The dimensions of canonical and structure sheaf cohomology in complementary degrees agree. -/
theorem dual_canonical {q l : ℕ} (h : q+l=n) :
    finrank ℂ ((canonicalLine E M).cohomology q) =
      finrank ℂ (holomorphicCohomology E M l) :=
  (groupComparison E M e (canonicalLine E M).moduleSheaf q).symm.finrank_eq.trans <|
    (comparison_abstract (ComplexGeometry.ANNSComparison.pure E M e) (bundleIso E M e (canonicalLine E M)) h).trans
      (groupDualCanonical E M e l).finrank_eq

set_option backward.isDefEq.respectTransparency false in
/-- Top structure sheaf cohomology has the dimension of the space of holomorphic top forms. -/
theorem dual_structure :
    finrank ℂ (holomorphicCohomology E M n) =
      finrank ℂ (canonicalLine E M).sections :=
  (groupStructure E M e n).symm.finrank_eq.trans <|
    (comparison_abstract (ComplexGeometry.ANNSComparison.pure E M e) (bundleIso E M e (trivial E M))
      (Nat.add_zero n)).trans (groupDualStructure E M e).finrank_eq

/-- Line bundle cohomology vanishes above the complex dimension. -/
theorem vanishes_line {q : ℕ} (hq : n < q) : Subsingleton (L.cohomology q) := by
  have := exceeds_abstract (ComplexGeometry.ANNSComparison.pure E M e) (bundleIso E M e L) hq
  exact (groupComparison E M e L.moduleSheaf q).symm.injective.subsingleton

/-- Structure sheaf cohomology vanishes above the complex dimension. -/
theorem vanishes_structure {q : ℕ} (hq : n < q) :
    Subsingleton (holomorphicCohomology E M q) := by
  have := exceeds_abstract (ComplexGeometry.ANNSComparison.pure E M e) (bundleIso E M e (trivial E M)) hq
  exact (groupStructure E M e q).symm.injective.subsingleton

set_option backward.isDefEq.respectTransparency false in
/-- If the canonical bundle is trivial and every functional factors through a fixed map,
then top cohomology of the locally free module has dimension at most one. -/
theorem dual_frames
    {r : ℕ} (hf : HasFrames E M N r) (hk : (canonicalLine E M).IsTrivial)
    (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E M))
    (h : ∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E M),
      ∃ c : ℂ, f = π ≫ scalarEnd _ c) :
    finrank ℂ (moduleCohomology N n) ≤ 1 :=
  ((groupComparison E M e N n).symm.finrank_eq.trans
    (comparison_abstract (ComplexGeometry.ANNSComparison.pure E M e) (framedBundleIso E M e N hf)
      (Nat.add_zero n))).le.trans (groupDualBound E M e N hf hk π h)

end ComplexGeometry.SerreDuality
