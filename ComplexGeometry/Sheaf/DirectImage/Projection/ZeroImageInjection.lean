module

public import ComplexGeometry.Sheaf.DirectImage.HigherImageSequence
public import ComplexGeometry.Sheaf.StructureResolution.StructureStalkValue

/-!
# Injectivity on the stalks of the zeroth higher direct image
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]
  {p : M → N} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

theorem mono_higherDirectImageMap_zero (f : A ⟶ B) [Mono f] :
    Mono (higherDirectImageMap hp 0 f) := by
  let G := holomorphicPushforward hp
  have := preservesFiniteLimits_holomorphicPushforward hp
  let e := G.rightDerivedZeroIsoSelf
  have hm : Mono ((G.rightDerived 0).map f ≫ e.hom.app B) := by
    rw [e.hom.naturality]
    infer_instance
  exact mono_of_mono ((G.rightDerived 0).map f) (e.hom.app B)

theorem injective_zeroImageMap_of_mono (f : A ⟶ B) [Mono f] (y : N) :
    Injective (moduleStalkMap y (higherDirectImageMap hp 0 f)) := by
  let := mono_higherDirectImageMap_zero hp f
  exact injective_moduleStalkMap y _

end ComplexGeometry
