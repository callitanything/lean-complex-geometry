module

public import ComplexGeometry.Sheaf.Support.FiniteSupport
import ComplexGeometry.Sheaf.Stalk.StalkExact
public import ComplexGeometry.Sheaf.Stalk.StalkSection

/-!
# Surjectivity and isomorphisms tested on stalks
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer holomorphicGerms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {U V : Opens M} {x : M}
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

theorem moduleStalkMap_ext {φ ψ : A ⟶ B}
    (h : ∀ x v, moduleStalkMap x φ v = moduleStalkMap x ψ v) : φ = ψ := by
  ext U t
  apply eq_of_moduleGerm_eq
  intro y hy
  rw [← moduleStalkMap_germ,← moduleStalkMap_germ]
  exact h _ _

theorem moduleStalkMap_zero_map (x : M) (v : moduleStalk A x) :
    moduleStalkMap x (0 : A ⟶ B) v = 0 := by
  obtain ⟨U,_,hx,a,rfl⟩ := exists_moduleGerm v (show x ∈ (⊤ : Opens M) from trivial)
  rw [moduleStalkMap_germ]
  exact map_zero (moduleGerm B hx)

theorem epi_of_surjective_moduleStalkMap (φ : A ⟶ B)
    (h : ∀ x, Surjective (moduleStalkMap x φ)) : Epi φ := by
  constructor
  intro C a b he
  apply moduleStalkMap_ext
  intro x v
  obtain ⟨w,rfl⟩ := h x v
  rw [← moduleStalkMap_comp,← moduleStalkMap_comp,he]

theorem isIso_of_bijective_moduleStalkMap (φ : A ⟶ B)
    (h : ∀ x, Bijective (moduleStalkMap x φ)) : IsIso φ := by
  have := mono_of_injective_moduleStalkMap φ (fun x ↦ (h x).1)
  have := epi_of_surjective_moduleStalkMap φ (fun x ↦ (h x).2)
  exact isIso_of_mono_of_epi φ

theorem cohomologyZeroGerm_naturality (φ : A ⟶ B) (x : M) (u : moduleCohomology A 0) :
    cohomologyZeroGerm B x (moduleCohomologyMap 0 φ u) =
      moduleStalkMap x φ (cohomologyZeroGerm A x u) := by
  change moduleGerm B _ (moduleCohomologyZero B _) =
    moduleStalkMap x φ (moduleGerm A (show x ∈ (⊤ : Opens M) from trivial) _)
  rw [moduleCohomologyZero_naturality,moduleStalkMap_germ]

end ComplexGeometry
