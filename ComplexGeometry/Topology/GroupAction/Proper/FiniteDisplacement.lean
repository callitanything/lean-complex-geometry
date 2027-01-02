module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.Int

/-! # Proper discontinuity with finite integer fibers -/

public section

open Function Set

namespace ComplexGeometry

/-- Finite fibers of an integer displacement suffice for proper discontinuity. -/
theorem properlyDiscontinuousSMul_of_finite_integer_displacement {G X : Type*} [Group G]
    [TopologicalSpace X] [MulAction G X]
    (k : G → ℤ) (hk : ∀ n, {g | k g = n}.Finite)
    (f : X × X → ℝ) (hf : Continuous f)
    (he : ∀ (g : G) (x : X), f (x, g • x) = k g) :
    ProperlyDiscontinuousSMul G X := by
  classical
  refine ⟨?_⟩
  intro K T hK hT
  let S : Set ℤ := {n | (n : ℝ) ∈ f '' (K ×ˢ T)}
  have hS : S.Finite := by
    have hcompact : IsCompact (f '' (K ×ˢ T)) := (hK.prod hT).image hf
    exact (Int.isClosedEmbedding_coe_real.isCompact_preimage hcompact).finite_of_discrete
  have hfinite : (k ⁻¹' S).Finite := by
    refine (hS.biUnion (fun n hn ↦ hk n)).subset ?_
    intro g hg
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨k g, hg, rfl⟩
  apply hfinite.subset
  intro g hg
  obtain ⟨_, ⟨x, hx, hxy⟩, hy⟩ := hg
  have hxt : g • x ∈ T := by
    change g • x = _ at hxy
    exact hxy.symm ▸ hy
  exact ⟨(x, g • x), ⟨hx, hxt⟩, he g x⟩


end ComplexGeometry
