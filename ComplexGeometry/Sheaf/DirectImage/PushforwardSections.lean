module

public import ComplexGeometry.Sheaf.Cohomology.CohomologyZero
public import ComplexGeometry.Sheaf.Coherent.FiniteCohomology

/-!
# A natural identification on zeroth cohomology for arbitrary analytic modules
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

def modulePushforwardZeroAddEquiv (A : SheafOfModules.{0} (holomorphicStructureSheaf E M)) :
    moduleCohomology A 0 ≃+ moduleCohomology ((holomorphicPushforward hp).obj A) 0 :=
  (moduleCohomologyZero A).trans
    (moduleCohomologyZero ((holomorphicPushforward hp).obj A)).symm

private theorem modulePushforwardZeroAddEquiv_app (x : moduleCohomology A 0) :
    moduleCohomologyZero _ (modulePushforwardZeroAddEquiv hp A x) = moduleCohomologyZero A x :=
  (moduleCohomologyZero ((holomorphicPushforward hp).obj A)).apply_symm_apply _

private theorem modulePushforwardZeroAddEquiv_map (g : A ⟶ B) (x : moduleCohomology A 0) :
    modulePushforwardZeroAddEquiv hp B (moduleCohomologyMap 0 g x) =
      moduleCohomologyMap 0 ((holomorphicPushforward hp).map g) (modulePushforwardZeroAddEquiv hp A x) := by
  apply (moduleCohomologyZero ((holomorphicPushforward hp).obj B)).injective
  refine ((modulePushforwardZeroAddEquiv_app hp _).trans (moduleCohomologyZero_naturality g x)).trans ?_
  symm
  exact (moduleCohomologyZero_naturality ((holomorphicPushforward hp).map g) _).trans
    (congrArg (fun t ↦ g.val.app (op ⊤) t) (modulePushforwardZeroAddEquiv_app hp x))

variable (A) in
def modulePushforwardZero :
    moduleCohomology A 0 ≃ₗ[ℂ] moduleCohomology ((holomorphicPushforward hp).obj A) 0 where
  toAddEquiv := modulePushforwardZeroAddEquiv hp A
  map_smul' := by
    intro c x
    have he := modulePushforwardZeroAddEquiv_map hp (scalarEnd A c) x
    rw [scalarEnd_pushforward] at he
    exact he

theorem modulePushforwardZero_apply (x : moduleCohomology A 0) :
    moduleCohomologyZero _ (modulePushforwardZero hp A x) = moduleCohomologyZero A x :=
  modulePushforwardZeroAddEquiv_app hp x

theorem modulePushforwardZero_naturality (g : A ⟶ B) (x : moduleCohomology A 0) :
    modulePushforwardZero hp B (moduleCohomologyMap 0 g x) =
      moduleCohomologyMap 0 ((holomorphicPushforward hp).map g) (modulePushforwardZero hp A x) :=
  modulePushforwardZeroAddEquiv_map hp g x

end ComplexGeometry
