module

import ComplexGeometry.Topology.FiberBundle.Exact.ProductPathHomotopy
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberProductChart
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Paths in a fiber from the image of the fundamental group
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Topology

namespace ComplexGeometry

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X]

private theorem null_trans_of_cast {a b : B} (he : b = a) {α : Path a a} {β : Path a b}
    (h : α.Homotopic (β.cast rfl he.symm)) :
    (α.symm.trans β).Homotopic ((Path.refl a).cast rfl he) := by
  subst b
  exact (Path.Homotopic.hcomp (Path.Homotopic.refl _) h.symm).trans
    (Path.Homotopic.symm_trans α)

/-- Alter a path by an initial loop and lift a contraction of its
projection while fixing both endpoints. -/
theorem HasLocalProducts.joinedIn_of_projected_path_mem_range
    {p : C(X,B)} (h : HasLocalProducts p) {x y : X} (γ : Path x y) (he : p y = p x)
    (hm : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((γ.map p.continuous).cast rfl he.symm)) ∈
        (FundamentalGroup.map p x).range) :
    JoinedIn (p ⁻¹' {p x}) x y := by
  obtain ⟨g,hg⟩ := hm
  obtain ⟨α,hα⟩ := Quotient.mk_surjective g.toPath
  have ha : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α) = g :=
    congrArg FundamentalGroup.fromPath hα
  rw [← ha] at hg
  have hh : (α.map p.continuous).Homotopic ((γ.map p.continuous).cast rfl he.symm) :=
    Quotient.exact (congrArg FundamentalGroup.toPath hg)
  have hn : ((α.symm.trans γ).map p.continuous).Homotopic ((Path.refl (p x)).cast rfl he) := by
    rw [Path.map_trans, ← Path.map_symm]
    exact null_trans_of_cast he hh
  obtain ⟨ω,_,hω⟩ := h.exists_lift_homotopic_path _ hn
  exact ⟨ω,fun t ↦ congrArg (fun δ : Path (p x) (p y) ↦ δ t) hω⟩

end ComplexGeometry
