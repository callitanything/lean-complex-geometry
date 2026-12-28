module

public import ComplexGeometry.LineBundle.Projection.HigherProjection
public import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
public import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
public import ComplexGeometry.LineBundle.Cohomology.Basic

/-!
# Projection for the pullback of a line on the base
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer Oka.Grauert.Locality
open HolomorphicModule OpenImage

namespace LineCocycle

variable {E F ι κ ν : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y] {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  (L : LineCocycle F Y ι) (q : ℕ)
  {R : LineCocycle F Y ν}
  (φ : R.moduleSheaf ≅ higherDirectImage hp
    (SheafOfModules.unit (holomorphicStructureSheaf E X)) q)

def pullbackProjectionIso :
    (R.tensor L).moduleSheaf ≅ higherDirectImage hp (L.pullback hp).moduleSheaf q :=
  let G := (holomorphicPushforward hp).rightDerived q
  (trivial E X).higherProjectionIso hp L q (φ ≪≫ G.mapIso (trivialModuleIso E X).symm) ≪≫
    G.mapIso (L.pullback hp).trivialTensor.moduleIso

/-- The projection formula on base cohomology in any degree. -/
def pullbackImageCohomologyEquiv (n : ℕ) :
    moduleCohomology (higherDirectImage hp (L.pullback hp).moduleSheaf q) n ≃ₗ[ℂ]
      (R.tensor L).cohomology n :=
  moduleCohomologyEquiv n (L.pullbackProjectionIso hp q φ).symm

end LineCocycle

end ComplexGeometry
