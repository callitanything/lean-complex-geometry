module

public import ComplexGeometry.Sheaf.DirectImage.Edge.ImageSyzygy
public import ComplexGeometry.Sheaf.DirectImage.Vanishing.AcyclicDirectImage

/-!
# Leray in degrees at least two with direct images in degrees zero and one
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
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)}

variable (h₀ : ∀ k, Subsingleton (moduleCohomology ((holomorphicPushforward hp).obj A) (k+2)))
  (hz : ∀ q : ℕ, 2 ≤ q → IsZero (higherDirectImage hp A q))

include hz in
theorem isZero_higherDirectImage_syzygy (J : InjectiveResolution A) (q : ℕ) :
    IsZero (higherDirectImage hp (syz J 1) (q+1)) :=
  IsZero.of_iso (hz (q+2) (by omega)) (syzygyImageShift hp J q)

/-- With no direct images above degree one, and no cohomology of the
ordinary direct image above degree one, compute every cohomology group
in degree at least two from the first image. -/
def higherCohomologyFirstImageEquiv (n : ℕ) :
    moduleCohomology A (n+2) ≃ₗ[ℂ] moduleCohomology (higherDirectImage hp A 1) (n+1) :=
  let J := injectiveResolution A
  (syzygyCohomologyShift J n).symm.trans
    ((acyclicDirectImageEquiv hp (syz J 1) (isZero_higherDirectImage_syzygy hp hz J)
      (n+1)).trans (imageCyclesEquiv hp J h₀ n))

end ComplexGeometry
