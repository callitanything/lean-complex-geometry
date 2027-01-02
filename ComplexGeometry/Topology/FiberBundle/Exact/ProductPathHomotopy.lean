module

import ComplexGeometry.Topology.Covering.Lift.CompactHomotopyLift
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberProductChart
public import Mathlib.Topology.Homotopy.Path
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Lifting a homotopy of paths relative to their endpoints
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} (h : HasLocalProducts p)

include h

theorem HasLocalProducts.exists_lift_homotopic_path {x y : X}
    (γ : Path x y) {δ : Path (p x) (p y)}
    (hγ : (γ.map p.continuous).Homotopic δ) :
    ∃ ω : Path x y, γ.Homotopic ω ∧ ω.map p.continuous = δ := by
  obtain ⟨H⟩ := hγ
  obtain ⟨G, hG, hG0, hfixed⟩ := h.exists_lift_compact_homotopy
    H.toHomotopy.toContinuousMap γ.toContinuousMap (fun t ↦ by simp)
  have hsource (s : I) : G (s, 0) = x := by
    have hh := hfixed 0 (by intro t; simp) s
    simpa using hh
  have htarget (s : I) : G (s, 1) = y := by
    have hh := hfixed 1 (by intro t; simp) s
    simpa using hh
  let ω : Path x y := {
    toFun := fun t ↦ G (1, t)
    continuous_toFun := G.continuous.comp (continuous_const.prodMk continuous_id)
    source' := hsource 1
    target' := htarget 1 }
  refine ⟨ω, ?_, ?_⟩
  · refine ⟨{ toFun := G
              continuous_toFun := G.continuous
              map_zero_left := hG0
              map_one_left := fun _ ↦ rfl
              prop' := ?_ }⟩
    intro s z hz
    rcases hz with hz | hz
    · subst z
      simpa using hsource s
    · have hz' : z = 1 := hz
      subst z
      simpa using htarget s
  · ext t
    have hh := hG (1, t)
    simpa [ω] using hh

end ComplexGeometry
