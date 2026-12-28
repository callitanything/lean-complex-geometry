module

public import ComplexGeometry.Sheaf.Coherent.Grauert
public import ComplexGeometry.Sheaf.Cohomology.Basic
public import Oka.FiniteCohomology
public import Oka.ModuleFlasque

/-!
# Vanishing for injective modules and their direct images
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

variable (A) [CategoryTheory.Injective A]

theorem subsingleton_moduleCohomology_of_injective (n : ℕ) :
    Subsingleton (moduleCohomology A (n+1)) :=
  Oka.Cartan.flasque_acyclic n (Oka.Grauert.flasque A)

theorem subsingleton_moduleCohomology_pushforward_of_injective (n : ℕ) :
    Subsingleton (moduleCohomology ((holomorphicPushforward hp).obj A) (n+1)) :=
  Oka.Cartan.flasque_acyclic n
    (Oka.Cartan.push_flasque (TopCat.ofHom ⟨p,hp.continuous⟩) (Oka.Grauert.flasque A))

end ComplexGeometry
