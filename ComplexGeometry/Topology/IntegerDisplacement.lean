module

public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Proper discontinuity detected by finitely many integer coordinates
-/

public section

open Function

namespace ComplexGeometry

theorem properlyDiscontinuousSMul_of_integer_displacement {G X ι : Type*} [Group G]
    [TopologicalSpace X] [MulAction G X] [Finite ι]
    (k : G → ι → ℤ) (hk : Injective k)
    (f : ι → X × X → ℝ) (hf : ∀ i, Continuous (f i))
    (he : ∀ (g : G) (x : X) (i : ι), f i (x, g • x) = k g i) :
    ProperlyDiscontinuousSMul G X := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  refine ⟨?_⟩
  intro K T hK hT
  let S : ι → Set ℤ := fun i => {z | (z : ℝ) ∈ f i '' (K ×ˢ T)}
  have hS (i : ι) : (S i).Finite := by
    have hcompact : IsCompact (f i '' (K ×ˢ T)) := (hK.prod hT).image (hf i)
    exact (Int.isClosedEmbedding_coe_real.isCompact_preimage hcompact).finite_of_discrete
  have hfinite : {u : ι → ℤ | ∀ i, u i ∈ S i}.Finite := Set.Finite.pi' hS
  apply (hfinite.preimage hk.injOn).subset
  intro g hg i
  obtain ⟨_, ⟨x, hx, hxy⟩, hy⟩ := hg
  have hxt : g • x ∈ T := by
    change g • x = _ at hxy
    exact hxy.symm ▸ hy
  exact ⟨(x, g • x), ⟨hx, hxt⟩, he g x i⟩

end ComplexGeometry
