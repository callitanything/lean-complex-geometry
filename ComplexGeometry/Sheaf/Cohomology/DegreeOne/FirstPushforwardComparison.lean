module

public import ComplexGeometry.Algebra.LinearMap.CokernelComparison
public import ComplexGeometry.Sheaf.DirectImage.PushforwardSections
public import ComplexGeometry.Sheaf.Cohomology.InjectiveAcyclic
public import ComplexGeometry.Sheaf.Cohomology.CohomologyShift
public import ComplexGeometry.Sheaf.Coherent.Grauert
public import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic

/-!
# Comparison in degree one by cokernels of restrictions on global sections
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

variable {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))}
  (hS : S.ShortExact) (hP : (S.map (holomorphicPushforward hp)).ShortExact)
  [CategoryTheory.Injective S.X₂]

def firstPushforwardEquiv :
    moduleCohomology S.X₁ 1 ≃ₗ[ℂ] moduleCohomology ((holomorphicPushforward hp).obj S.X₁) 1 :=
  linearCokernelEquiv
    (moduleCohomologyMap_exact_δ hS 0) (moduleCohomologyMap_exact_δ hP 0)
    (surjective_moduleCohomologyδ hS (subsingleton_moduleCohomology_of_injective S.X₂) 0)
    (surjective_moduleCohomologyδ hP
      (subsingleton_moduleCohomology_pushforward_of_injective hp S.X₂) 0)
    (modulePushforwardZero hp S.X₂) (modulePushforwardZero hp S.X₃)
    (modulePushforwardZero_naturality hp S.g)

theorem firstPushforwardEquiv_δ (x : moduleCohomology S.X₃ 0) :
    firstPushforwardEquiv hp hS hP (moduleCohomologyδ hS 0 x) =
      moduleCohomologyδ hP 0 (modulePushforwardZero hp S.X₃ x) :=
  linearCokernelEquiv_apply _ _ _ _ _ _ _ _

end ComplexGeometry
