module

public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology
import ComplexGeometry.Topology.Homotopy.HomotopicMaps

/-!
# Surjectivity on first homology and restriction of the base
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] (p : C(X, B))
  {U : Opens B} (a : U)

theorem RationalHomology.surjective_map_homeomorph (n : ℕ) (e : X ≃ₜ B) :
    Surjective (map e.toContinuousMap n) := by
  intro y
  refine ⟨map e.symm.toContinuousMap n y, ?_⟩
  rw [map_comp_apply]
  have he : e.toContinuousMap.comp e.symm.toContinuousMap = ContinuousMap.id B := by
    ext z
    exact e.apply_symm_apply z
  rw [he, map_id]
  rfl

theorem surjective_inclusionInTube_iff :
    Surjective (RationalHomology.map (inclusionInTube p a) 1) ↔
      Surjective (RationalHomology.map (ContinuousMap.subtypeVal (p.restrictPreimage U ⁻¹' {a})) 1) := by
  let e : (p ⁻¹' {a.val}) ≃ₜ (p.restrictPreimage U ⁻¹' {a}) :=
    tubeFiberHomeomorph p.continuous a
  constructor
  · intro h z
    obtain ⟨x, hx⟩ := h z
    refine ⟨RationalHomology.map e.toContinuousMap 1 x, ?_⟩
    change RationalHomology.map ((ContinuousMap.subtypeVal (p.restrictPreimage U ⁻¹' {a})).comp e.toContinuousMap) 1 x = z at hx
    rw [← RationalHomology.map_comp_apply] at hx
    exact hx
  · intro h z
    obtain ⟨x, hx⟩ := h z
    obtain ⟨y, hy⟩ := RationalHomology.surjective_map_homeomorph 1 e x
    refine ⟨y, ?_⟩
    change RationalHomology.map ((ContinuousMap.subtypeVal (p.restrictPreimage U ⁻¹' {a})).comp e.toContinuousMap) 1 y = z
    rw [← RationalHomology.map_comp_apply, hy]
    exact hx

theorem surjective_subtypeVal_fiber_iff :
    Surjective (RationalHomology.map (ContinuousMap.subtypeVal (p ⁻¹' {a.val})) 1) ↔
    Surjective (RationalHomology.map
      ((ContinuousMap.subtypeVal (p ⁻¹' (U : Set B))).comp
        (ContinuousMap.subtypeVal (p.restrictPreimage U ⁻¹' {a}))) 1) := by
  let e : (p ⁻¹' {a.val}) ≃ₜ (p.restrictPreimage U ⁻¹' {a}) :=
    tubeFiberHomeomorph p.continuous a
  let f := ContinuousMap.subtypeVal (p ⁻¹' {a.val})
  let g := (ContinuousMap.subtypeVal (p ⁻¹' (U : Set B))).comp
    (ContinuousMap.subtypeVal (p.restrictPreimage U ⁻¹' {a}))
  have hfg : g.comp e.toContinuousMap = f := by
    ext z
    rfl
  constructor
  · intro h z
    obtain ⟨x, hx⟩ := h z
    refine ⟨RationalHomology.map e.toContinuousMap 1 x, ?_⟩
    change RationalHomology.map f 1 x = z at hx
    change RationalHomology.map g 1 (RationalHomology.map e.toContinuousMap 1 x) = z
    rw [RationalHomology.map_comp_apply, hfg]
    exact hx
  · intro h z
    obtain ⟨x, hx⟩ := h z
    obtain ⟨y, hy⟩ := RationalHomology.surjective_map_homeomorph 1 e x
    refine ⟨y, ?_⟩
    change RationalHomology.map g 1 x = z at hx
    change RationalHomology.map f 1 y = z
    rw [← hfg, ← RationalHomology.map_comp_apply, hy]
    exact hx

end ComplexGeometry
