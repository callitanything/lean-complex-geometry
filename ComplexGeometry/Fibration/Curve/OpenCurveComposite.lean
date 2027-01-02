module

import ComplexGeometry.Fibration.Curve.CurveOpenMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Detecting openness to a curve by postcomposition
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

theorem isOpenMap_of_open_comp_to_curve {B : Type*}
    [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) {g : B → ℂ}
    (ho : IsOpenMap (g ∘ p)) : IsOpenMap p := by
  classical
  let := ChartedSpace.locallyConnectedSpace E M
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hxS, rfl⟩
  obtain ⟨U, hUS, hUo, hxU, hUc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance x S (hS.mem_nhds hxS)
  let W : Opens M := ⟨U, hUo⟩
  let : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp hUc.isPreconnected
  let q : W → B := fun z ↦ p z
  have hq : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ q := hp.comp (contMDiff_subtypeVal (U := W))
  have hn : ∃ a b : W, q a ≠ q b := by
    by_contra hn
    push Not at hn
    have he : (g ∘ p) '' U = {g (p x)} := by
      ext z
      constructor
      · rintro ⟨u, hu, rfl⟩
        have h := hn ⟨u, hu⟩ ⟨x, hxU⟩
        simpa only [Set.mem_singleton_iff, Function.comp_apply, q] using congrArg g h
      · intro hz
        rw [Set.mem_singleton_iff] at hz
        exact ⟨x, hxU, hz.symm⟩
    exact not_isOpen_singleton (g (p x)) (he ▸ ho U hUo)
  have hopen := isOpenMap_of_nonconstant_to_curve hq hn
  have hr : IsOpen (Set.range q) := by
    simpa only [Set.image_univ] using hopen Set.univ isOpen_univ
  apply Filter.mem_of_superset (hr.mem_nhds ⟨⟨x, hxU⟩, rfl⟩)
  rintro z ⟨u, rfl⟩
  exact ⟨u.val, hUS u.property, rfl⟩

end ComplexGeometry
