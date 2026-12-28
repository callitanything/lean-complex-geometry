module

public import ComplexGeometry.Manifold.Germ.GermPullback

/-!
# Pullback of functions to a single fibre of holomorphic germs
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M} {b : B} {x : M}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)

namespace holomorphicGerms

/-- The pullback with a fixed choice of target point. -/
def pullbackAt (e : i b = x) : holomorphicGerms E x →ₐ[ℂ] holomorphicGerms F b := by
  subst x
  exact pullback (hi b)

theorem pullbackAt_rfl :
    pullbackAt hi (rfl : i b = i b) = pullback (hi b) := rfl

theorem value_pullbackAt (e : i b = x) (u : holomorphicGerms E x) :
    value (pullbackAt hi e u) = value u := by
  subst x
  exact value_pullback (hi b) u

/-- All components of the inverse image of a function germ. -/
def fibrePullback (x : M) :
    holomorphicGerms E x →ₐ[ℂ] (∀ b : ↥(i ⁻¹' {x}), holomorphicGerms F b.val) :=
  AlgHom.pi fun b ↦ pullbackAt hi (show i b.val = x from b.property)

theorem fibrePullback_apply (u : holomorphicGerms E x) (a : ↥(i ⁻¹' {x})) :
    fibrePullback hi x u a = pullbackAt hi (show i a.val = x from a.property) u := rfl

theorem value_fibrePullback (u : holomorphicGerms E x) (a : ↥(i ⁻¹' {x})) :
    value (fibrePullback hi x u a) = value u :=
  value_pullbackAt hi (show i a.val = x from a.property) u

theorem subsingleton_fibre_of_surjective (h : Surjective (fibrePullback hi x)) :
    Subsingleton ↥(i ⁻¹' {x}) := by
  classical
  constructor
  intro a c
  by_contra hn
  obtain ⟨u,hu⟩ := h (fun d ↦ if d = a then 1 else 0)
  have he := (value_fibrePullback hi u a).trans (value_fibrePullback hi u c).symm
  simp [hu, Ne.symm hn] at he

theorem surjective_pullbackAt_of_surjective (h : Surjective (fibrePullback hi x))
    (e : i b = x) : Surjective (pullbackAt hi e) :=
  (Function.surjective_eval (β := fun a : ↥(i ⁻¹' {x}) ↦ ↥(holomorphicGerms F a.val))
    ⟨b,e⟩).comp h

end holomorphicGerms

end ComplexGeometry
