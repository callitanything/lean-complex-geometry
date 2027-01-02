module

public import ComplexGeometry.Sheaf.DirectImage.Edge.ImageSyzygy
public import ComplexGeometry.Sheaf.Cohomology.DegreeOne.FirstPushforwardComparison
public import ComplexGeometry.Sheaf.Cohomology.DegreeOne.ModuleFirstEdge
import ComplexGeometry.Sheaf.DirectImage.DirectImageResolution

/-!
# The second Leray edge map and the comparison in degree two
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

/-- Shift to the first edge map, then apply the connecting isomorphism
on the base. -/
def moduleSecondEdge (A : SheafOfModules.{0} (holomorphicStructureSheaf E M)) :
    moduleCohomology A 2 →ₗ[ℂ] moduleCohomology (higherDirectImage hp A 2) 0 :=
  let J := injectiveResolution A
  (moduleCohomologyEquiv 0 (syzygyImageShift hp J 0)).toLinearMap.comp
    ((moduleFirstEdge hp (syz J 1)).comp (syzygyCohomologyShift J 0).symm.toLinearMap)

variable (h₀ : ∀ k, Subsingleton (moduleCohomology ((holomorphicPushforward hp).obj A) (k+2)))
  (h₁ : Subsingleton (moduleCohomology (higherDirectImage hp A 1) 2))

include h₀ h₁ in
theorem surjective_moduleSecondEdge :
    Surjective (moduleSecondEdge hp A) := by
  let J := injectiveResolution A
  have hs := (imageCyclesEquiv hp J h₀ 1).injective.subsingleton
  exact (moduleCohomologyEquiv 0 (syzygyImageShift hp J 0)).surjective.comp
    ((moduleFirstEdge_surjective hp (syz J 1) hs).comp (syzygyCohomologyShift J 0).symm.surjective)

include h₀ h₁ in
theorem bijective_moduleSecondEdge_of_subsingleton
    (h : Subsingleton (moduleCohomology (higherDirectImage hp A 1) 1)) :
    Bijective (moduleSecondEdge hp A) := by
  let J := injectiveResolution A
  have hs := (imageCyclesEquiv hp J h₀ 0).injective.subsingleton
  exact ⟨(moduleCohomologyEquiv 0 (syzygyImageShift hp J 0)).injective.comp
    ((moduleFirstEdge_injective hp (syz J 1) hs).comp (syzygyCohomologyShift J 0).symm.injective),
    surjective_moduleSecondEdge hp h₀ h₁⟩

/-- The degree-two Leray comparison. Only the second direct image and
the cohomology in degrees at least two of the ordinary image need vanish. -/
def secondDirectImageEquiv (hz : IsZero (higherDirectImage hp A 2)) :
    moduleCohomology A 2 ≃ₗ[ℂ] moduleCohomology (higherDirectImage hp A 1) 1 :=
  let J := injectiveResolution A
  let hs := IsZero.of_iso hz (syzygyImageShift hp J 0)
  let K := injectiveResolution (syz J 1)
  letI : CategoryTheory.Injective (row K 0).X₂ := K.injective 0
  (syzygyCohomologyShift J 0).symm.trans
    ((firstPushforwardEquiv hp (row_exact K 0)
      (shortExact_pushforward_row hp K 0 hs)).trans (imageCyclesEquiv hp J h₀ 0))

end ComplexGeometry
