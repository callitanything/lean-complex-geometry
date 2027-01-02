module

import ComplexGeometry.Topology.FiberBundle.Transport.ProductTransport
import ComplexGeometry.Topology.FiberBundle.LocalProduct.CompactProduct
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.NormalizedProduct
import ComplexGeometry.Topology.FiberBundle.LocalProduct.GlobalCoordinates
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Global products over plane charts
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} {U : Set B}

namespace HasLocalProducts

/-- Parametrize all fibers over a plane by the fiber at a prescribed point. -/
theorem exists_parametrizations (h : HasLocalProducts p) (a : ↥U ≃ₜ ℝ × ℝ) {b : B}
    (hb : b ∈ U) :
    ∃ e : ↥U → ↥(p ⁻¹' {b}) → X, Continuous (uncurry e) ∧
      ∀ u, BijOn (e u) univ (p ⁻¹' {u.val}) := by
  classical
  choose V hVo hVc hVt using h
  let T (c : B) : FiberTransport
      (fun c' (e : ↥(p ⁻¹' {b}) → X) ↦ BijOn e univ (p ⁻¹' {c'})) (V c) :=
    (Classical.choice (hVt c)).nonempty_transport (hVo c) _ |>.some
  let q : ℝ × ℝ → B := fun x ↦ (a.symm (x + a ⟨b, hb⟩)).val
  have hq : Continuous q := by
    dsimp [q]
    fun_prop
  have hq0 : q 0 = b := by simp [q]
  have he0 : BijOn (Subtype.val : ↥(p ⁻¹' {b}) → X) univ (p ⁻¹' {q 0}) := by
    rw [hq0]
    refine ⟨?_, ?_, ?_⟩
    · intro x _; exact x.property
    · intro x _ y _ hxy; exact Subtype.ext hxy
    · intro x hx; exact ⟨⟨x, hx⟩, trivial, rfl⟩
  obtain ⟨e, he, hr⟩ := exists_global_fiber_coordinates hq hVo
    (fun c ↦ ⟨c, hVc c⟩) T continuous_subtypeVal he0
  let r : U → ℝ × ℝ := fun u ↦ a u - a ⟨b, hb⟩
  have hrcont : Continuous r := by dsimp [r]; fun_prop
  have hqr (u : U) : q (r u) = u.val := by simp [q, r]
  refine ⟨fun u ↦ e (r u), ?_, ?_⟩
  · exact he.comp (hrcont.comp continuous_fst |>.prodMk continuous_snd)
  · intro u
    rw [← hqr u]
    exact hr (r u)

/-- Compactness of one fiber makes the parametrizations into a trivialization.
It can be taken to restrict to the identity over that point. -/
theorem exists_product [T2Space X] (h : HasLocalProducts p) (a : ↥U ≃ₜ ℝ × ℝ)
    {b : B} [CompactSpace ↥(p ⁻¹' {b})] (hb : b ∈ U) :
    ∃ t : FiberProductChart p U ↥(p ⁻¹' {b}), t.IsNormalized hb := by
  obtain ⟨e, he, hr⟩ := h.exists_parametrizations a hb
  obtain ⟨t⟩ := nonempty_fiberProductChart_of_bijOn he hr
  exact ⟨t.normalized hb, t.isNormalized_normalized hb⟩

end HasLocalProducts

end ComplexGeometry
