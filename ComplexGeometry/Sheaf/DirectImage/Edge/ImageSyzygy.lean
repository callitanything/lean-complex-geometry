module

public import ComplexGeometry.Algebra.Homological.Boundary.DerivedShift
public import ComplexGeometry.Sheaf.Coherent.Grauert
public import ComplexGeometry.Sheaf.Cohomology.CohomologyShift
public import ComplexGeometry.Sheaf.Derived.Presentation.FirstBoundaryRows
import ComplexGeometry.Sheaf.Cohomology.InjectiveAcyclic
public import ComplexGeometry.Sheaf.Cohomology.DegreeOne.ModuleFirstEdge
public import ComplexGeometry.Sheaf.DirectImage.Vanishing.AcyclicDirectImage

/-!
# Shifting the cohomology of the first syzygy on the base
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite
open Oka.Grauert Oka.Grauert.Resolution

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]
  {p : M → N} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  (J : InjectiveResolution A)

def syzygyImageShift (q : ℕ) :
    higherDirectImage hp (syz J 1) (q+1) ≅ higherDirectImage hp A (q+2) :=
  letI : CategoryTheory.Injective (row J 0).X₂ := J.injective 0
  rightDerivedShift (row_exact J 0) (holomorphicPushforward hp) q

def syzygyCohomologyShift (q : ℕ) :
    moduleCohomology (syz J 1) (q+1) ≃ₗ[ℂ] moduleCohomology A (q+2) :=
  moduleCohomologyShift (row_exact J 0)
    (subsingleton_moduleCohomology_of_injective (term J 0)) q

variable (h₀ : ∀ k, Subsingleton (moduleCohomology ((holomorphicPushforward hp).obj A) (k+2)))

include h₀ in
theorem subsingleton_imageBoundaries (k : ℕ) :
    Subsingleton (moduleCohomology
      (DirectImage.boundaries (holomorphicFunctionsMap hp).ringMap J) (k+1)) := by
  let σ := (holomorphicFunctionsMap hp).ringMap
  let e := moduleCohomologyShift (DirectImage.firstRow_shortExact σ J)
    (subsingleton_moduleCohomology_pushforward_of_injective hp (term J 0)) k
  have : Subsingleton (moduleCohomology (DirectImage.firstRow σ J).X₁ (k+2)) := h₀ k
  exact e.injective.subsingleton

include h₀ in
theorem bijective_imageCycles (q : ℕ) :
    Bijective (moduleCohomologyMap (q+1)
      (DirectImage.secondRow (holomorphicFunctionsMap hp).ringMap J).g) := by
  let h := DirectImage.secondRow_shortExact (holomorphicFunctionsMap hp).ringMap J
  let K := (DirectImage.secondRow (holomorphicFunctionsMap hp).ringMap J).X₁
  have : Subsingleton (moduleCohomology K (q+1)) := subsingleton_imageBoundaries hp J h₀ q
  have : Subsingleton (moduleCohomology K (q+2)) := subsingleton_imageBoundaries hp J h₀ (q+1)
  constructor
  · apply (LinearMap.injective_iff_eq_zero_of_exact (moduleCohomologyMap_exact h (q+1))).mpr
    exact Subsingleton.elim _ _
  · apply (LinearMap.surjective_iff_eq_zero_of_exact (moduleCohomologyMap_exact_δ h (q+1))).mpr
    exact Subsingleton.elim _ _

/-- The first direct image is the quotient of pushed cycles by boundaries
with vanishing positive cohomology. -/
def imageCyclesEquiv (q : ℕ) :
    moduleCohomology ((holomorphicPushforward hp).obj (syz J 1)) (q+1) ≃ₗ[ℂ]
      moduleCohomology (higherDirectImage hp A 1) (q+1) :=
  let σ := (holomorphicFunctionsMap hp).ringMap
  let f : moduleCohomology ((holomorphicPushforward hp).obj (syz J 1)) (q+1) →ₗ[ℂ]
      moduleCohomology (Cech.H σ J 1) (q+1) := moduleCohomologyMap (q+1) (DirectImage.secondRow σ J).g
  (LinearEquiv.ofBijective f (bijective_imageCycles hp J h₀ q)).trans
    (moduleCohomologyEquiv _ (Cech.iso (holomorphicFunctionsMap hp).ringMap J 1).symm)

end ComplexGeometry
