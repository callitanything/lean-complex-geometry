module

public import ComplexGeometry.Sheaf.Module.Coordinates.TupleRank

/-!
# A generator as a frame with one element

This is the converse of `IsFreeTuple.isFrame`.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry.HolomorphicModule

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {U : Opens X} {s : onOpen N U}

/-- One generator as a frame with one element. -/
theorem IsFrame.isFreeTuple (h : IsFrame N s) :
    IsFreeTuple (fun _ : Fin 1 ↦ s) := by
  constructor
  · intro W i t p hp
    obtain ⟨g,hg⟩ := (h i).surjective t
    refine ⟨W,le_rfl,hp,?_⟩
    have ht : HolomorphicModule.restrict N le_rfl t ∈ Submodule.span (HolomorphicFunction E W)
        (Set.range fun _ : Fin 1 ↦ HolomorphicModule.restrict N i s) := by
      rw [HolomorphicModule.restrict_self,← hg]
      exact Submodule.smul_mem _ g (Submodule.subset_span ⟨0,rfl⟩)
    exact ht
  · intro W i g hg j
    have h₀ : g 0 • HolomorphicModule.restrict N i s = 0 := by
      have h₁ : ∑ k, g k • HolomorphicModule.restrict N i s = 0 := hg
      rwa [Fin.sum_univ_one] at h₁
    rw [Subsingleton.elim j 0]
    exact (h i).injective (h₀.trans (zero_smul _ _).symm)

end ComplexGeometry.HolomorphicModule
