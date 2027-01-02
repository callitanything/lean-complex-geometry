module

import ComplexGeometry.Topology.FiberBundle.Exact.ProductPathHomotopy
import ComplexGeometry.Topology.FiberBundle.Exact.VerticalPaths
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberProductChart
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Exactness at the fundamental group of a space with local products
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} (h : HasLocalProducts p) {a : B} (x : ↥(p ⁻¹' {a}))

include h

theorem HasLocalProducts.mapOfEq_eq_one_iff (g : FundamentalGroup X x.val) :
    FundamentalGroup.mapOfEq p (show p x.val = a from x.property) g = 1 ↔
      ∃ k : FundamentalGroup ↥(p ⁻¹' {a}) x,
        FundamentalGroup.map (ContinuousMap.subtypeVal (p ⁻¹' {a})) x k = g := by
  constructor
  · intro hg
    obtain ⟨γ, hγ⟩ := Quotient.mk_surjective g.toPath
    have hg' : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g :=
      congrArg FundamentalGroup.fromPath hγ
    have hnull : (γ.map p.continuous).Homotopic (Path.refl (p x.val)) := by
      apply (mapOfEq_eq_one_iff_nullhomotopic p x γ).mp
      rw [hg']
      exact hg
    obtain ⟨ω, hhom, hvert⟩ := h.exists_lift_homotopic_path γ hnull
    obtain ⟨k, hk⟩ := exists_fundamentalGroup_of_vertical_path p x ω hvert
    refine ⟨k, hk.trans ?_⟩
    exact (congrArg FundamentalGroup.fromPath (Quotient.sound hhom)).symm.trans hg'
  · rintro ⟨k, rfl⟩
    exact mapOfEq_map_subtypeVal_eq_one p x k

end ComplexGeometry
