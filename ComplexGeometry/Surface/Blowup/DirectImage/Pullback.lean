module

import ComplexGeometry.LineBundle.Modification.HartogsUnit
import ComplexGeometry.Surface.Blowup.Canonical.Modification
public import ComplexGeometry.LineBundle.Pullback.PullbackUnit
public import ComplexGeometry.Surface.Blowup.PointBlowupManifold
import ComplexGeometry.LineBundle.Modification.HartogsPullback
import ComplexGeometry.Surface.Blowup.Canonical.Exceptional

/-!
# The direct image of a line bundle pulled back by a point blow-up
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory

open RiemannSphere
open scoped RiemannSphere

open LineCocycle

namespace PointBlowup

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type*} (L : LineCocycle E X ι)

theorem bijective_pullbackOn (U : Opens X) :
    Bijective (L.pullbackOn (contMDiff_blowdown e a) U) :=
  L.bijective_pullbackOn_of_codimTwo (codimension e a) isClosed_singleton
    (contMDiff_blowdown e a) (σ := lift e a)
    (fun _ h ↦ (contMDiffAt_lift e a h).contMDiffWithinAt)
    (fun _ _ ↦ rfl) (dense_image_lift e a) (fun x ↦ ⟨lift e a x,rfl⟩) U

theorem isIso_pullbackUnit : IsIso (L.pullbackUnit (contMDiff_blowdown e a)) :=
  L.isIso_pullbackUnit_of_bijective _ (bijective_pullbackOn e a L)

end PointBlowup

end ComplexGeometry
