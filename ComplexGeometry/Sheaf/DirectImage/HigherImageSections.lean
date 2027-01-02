module

public import ComplexGeometry.Sheaf.DirectImage.Edge.ImageSyzygy
public import ComplexGeometry.Sheaf.Cohomology.DegreeOne.ModuleFirstEdge

/-!
# Leray when every direct image is acyclic on the base
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite
open Oka.Grauert Oka.Grauert.Resolution

variable {E F : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B] [ChartedSpace F B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)

/-- If all the direct images, including degree zero, have vanishing
positive cohomology on the base, global cohomology is computed by
sections of the corresponding images. -/
def higherImageSectionsEquiv : ∀ (q : ℕ)
    (A : SheafOfModules.{0} (holomorphicStructureSheaf E X)),
    (∀ i, Subsingleton (moduleCohomology ((holomorphicPushforward hp).obj A) (i+1))) →
    (∀ j i : ℕ, Subsingleton (moduleCohomology (higherDirectImage hp A (j+1)) (i+1))) →
    moduleCohomology A (q+1) ≃ₗ[ℂ] moduleCohomology (higherDirectImage hp A (q+1)) 0
  | 0,A,h₀,_ => LinearEquiv.ofBijective (moduleFirstEdge hp A)
      ⟨moduleFirstEdge_injective hp A (h₀ 0),moduleFirstEdge_surjective hp A (h₀ 1)⟩
  | q+1,A,h₀,h => by
    let J := injectiveResolution A
    have hz (i : ℕ) :
        Subsingleton (moduleCohomology ((holomorphicPushforward hp).obj (syz J 1)) (i+1)) := by
      have := h 0 i
      exact (imageCyclesEquiv hp J (fun k ↦ h₀ (k+1)) i).injective.subsingleton
    have hr (j i : ℕ) :
        Subsingleton (moduleCohomology (higherDirectImage hp (syz J 1) (j+1)) (i+1)) := by
      have := h (j+1) i
      exact (moduleCohomologyEquiv (i+1) (syzygyImageShift hp J j)).injective.subsingleton
    exact (syzygyCohomologyShift J q).symm.trans
      ((higherImageSectionsEquiv q (syz J 1) hz hr).trans
        (moduleCohomologyEquiv 0 (syzygyImageShift hp J q)))

end ComplexGeometry
