module

import ComplexGeometry.Manifold.Embedding.EmbeddingSlice
public import ComplexGeometry.AnalyticSet.Equation.RegularEquation
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import ComplexGeometry.Manifold.Immersion.ImmersionSlice

/-!
# Closed smooth hypersurfaces and regular equations

A closed smooth hypersurface is given as a subset. There is no
line bundle or local divisor data in the definition.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

/-- A closed subset locally carried to a hyperplane in holomorphic coordinates. -/
structure IsSmoothHypersurface (F E : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] (S : Set M) : Prop where
  closed : IsClosed S
  slice : ∀ x ∈ S, IsHolomorphicSliceAt F ℂ E S x

variable {F E M : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    {S : Set M} {x : M}

theorem IsHolomorphicSliceAt.exists_regular_equation
    (h : IsHolomorphicSliceAt F ℂ E S x) :
    ∃ (U : Opens M) (f : M → ℂ), x ∈ U ∧ ∀ y ∈ U, IsRegularEquationAt E S f y := by
  obtain ⟨c,hx,he⟩ := h
  obtain ⟨U,hU,hVo,hxU⟩ := mem_nhds_iff.mp ((eventually_mem_set.mpr
    (c.open_source.mem_nhds hx)).and he)
  let p := ContinuousLinearMap.snd ℂ F ℂ
  refine ⟨⟨U,hVo⟩,p ∘ c,hxU,fun y hy ↦ ?_⟩
  have hs := (hU hy).1
  have hd := c.isLocalDiffeomorphAt _ _ _ hs
  have hp : ContMDiff 𝓘(ℂ,F × ℂ) 𝓘(ℂ) ∞ p := p.contDiff.contMDiff
  refine ⟨(hp (c y)).comp y hd.contMDiffAt,?_,?_⟩
  · filter_upwards [hVo.mem_nhds hy] with z hz
    exact (hU hz).2.symm
  · intro _
    rw [mfderiv_comp y ((hp _).mdifferentiableAt (by simp))
      (hd.contMDiffAt.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,p.fderiv]
    intro z
    obtain ⟨v,hv⟩ := (hd.mfderivToContinuousLinearEquiv (by simp)).surjective (0,z)
    refine ⟨v,?_⟩
    exact congrArg Prod.snd hv

theorem IsSmoothHypersurface.exists_regular_equation (h : IsSmoothHypersurface F E S) (x : M) :
    ∃ (U : Opens M) (f : M → ℂ), x ∈ U ∧ ∀ y ∈ U, IsRegularEquationAt E S f y := by
  by_cases hx : x ∈ S
  · exact (h.slice x hx).exists_regular_equation
  refine ⟨⟨Sᶜ,h.closed.isOpen_compl⟩,fun _ ↦ 1,hx,fun y hy ↦
    ⟨contMDiffAt_const,?_,fun h ↦ (one_ne_zero h).elim⟩⟩
  filter_upwards [h.closed.isOpen_compl.mem_nhds hy] with z hz
  exact iff_of_false one_ne_zero hz

variable [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℂ,F) ∞ X]
  {i : X → M} (e : E ≃ₗ[ℂ] F × ℂ)

include e in
theorem isSmoothHypersurface_of_closedEmbedding (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
    (hemb : Topology.IsClosedEmbedding i)
    (hinj : ∀ a, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i a)) :
    IsSmoothHypersurface F E (range i) := by
  refine ⟨hemb.isClosed_range,?_⟩
  rintro _ ⟨x,rfl⟩
  exact isHolomorphicSliceAt_of_embedding e hi hemb.isEmbedding (hinj x)

end ComplexGeometry
