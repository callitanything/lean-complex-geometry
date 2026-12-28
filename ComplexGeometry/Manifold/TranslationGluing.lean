module

public import ComplexGeometry.Manifold.HolomorphicFunction
public import ComplexGeometry.Manifold.ChartFunctions
public import ComplexGeometry.Surfaces.TranslationProjection

/-!
# Gluing holomorphic functions modulo a discrete subgroup of the complex plane
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {L : Submodule ℤ ℂ} [DiscreteTopology L] {U : X → Opens X}

theorem exists_holomorphic_to_translationQuotient (hU : ∀ x, x ∈ U x)
    (g : ∀ i, HolomorphicFunction E (U i))
    (hL : ∀ (i j : X) (x : X) (hi : x ∈ U i) (hj : x ∈ U j),
      g j ⟨x, hj⟩ - g i ⟨x, hi⟩ ∈ L) :
    ∃ f : X → AddAction.orbitRel.Quotient L ℂ, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f ∧
      ∀ (i : X) (x : U i), f x.val = translationProjection L (g i x) := by
  let f : X → AddAction.orbitRel.Quotient L ℂ :=
    fun x ↦ translationProjection L (g x ⟨x, hU x⟩)
  have hf (i : X) (x : U i) : f x.val = translationProjection L (g i x) := by
    apply (translationProjection_eq_iff L).mpr
    exact hL i x.val x.val x.property (hU x.val)
  refine ⟨f, ?_, hf⟩
  intro x
  obtain ⟨v, hv, hd⟩ := exists_local_representative (g x)
  have hloc := (isLocalDiffeomorph_translationProjection L).contMDiff.contMDiffAt.comp x
    (hd x (hU x))
  apply hloc.congr_of_eventuallyEq
  filter_upwards [(U x).isOpen.mem_nhds (hU x)] with y hy
  change f y = translationProjection L (v y)
  rw [hv ⟨y, hy⟩]
  exact hf x ⟨y, hy⟩

end ComplexGeometry
