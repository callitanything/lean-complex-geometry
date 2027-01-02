module

public import ComplexGeometry.Sheaf.DirectImage.HigherImageSequence
import ComplexGeometry.Algebra.Homological.Boundary.DerivedExact
import ComplexGeometry.Sheaf.Stalk.StalkIsomorphism

/-!
# Injectivity in degree one from surjectivity of the direct image map
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]
  {p : M → N} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))}

variable (h : S.ShortExact)
  (he : Epi ((holomorphicPushforward hp).map S.g))

include he in
theorem epi_higherDirectImageMap_zero : Epi (higherDirectImageMap hp 0 S.g) := by
  let F := holomorphicPushforward hp
  have := preservesFiniteLimits_holomorphicPushforward hp
  have he' : Epi (F.map S.g) := he
  let e := F.rightDerivedZeroIsoSelf
  have hm : Epi (e.inv.app S.X₂ ≫ (F.rightDerived 0).map S.g) := by
    rw [← e.inv.naturality]
    infer_instance
  exact epi_of_epi (e.inv.app S.X₂) _

include he h in
theorem higherDirectImageδ_zero_of_epi :
    higherDirectImageδ hp h 0 = 0 := by
  have := epi_higherDirectImageMap_zero hp he
  rw [← cancel_epi (higherDirectImageMap hp 0 S.g),comp_zero]
  exact rightDerivedMap_comp_δ h (holomorphicPushforward hp) 0

include he h in
theorem injective_firstImageMap_of_epi (y : N) :
    Function.Injective (moduleStalkMap y (higherDirectImageMap hp 1 S.f)) := by
  apply (LinearMap.injective_iff_eq_zero_of_exact (higherDirectImageδ_exact hp h 0 y)).mpr
  rw [higherDirectImageδ_zero_of_epi hp h he]
  exact LinearMap.ext (fun v ↦ moduleStalkMap_zero_map y v)

end ComplexGeometry
