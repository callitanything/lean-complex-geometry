module

public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple

/-!
# Global coefficients in a finite frame on an open set

The local coefficients given by generation agree by independence and
glue to a tuple of holomorphic functions on the given open set.
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka.Transfer
open Oka.Stein.Thickening
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens X} {x : X}
  {I : Type} [Fintype I] {s : I → onOpen N U}

set_option backward.isDefEq.respectTransparency false in
theorem IsFreeTuple.exists_coeff (h : IsFreeTuple s) (t : onOpen N U) :
    ∃ f : I → HolomorphicFunction E U, (∑ i, f i • s i) = t := by
  classical
  have hres {T Q : Opens X} (j : T ≤ Q) (g : HolomorphicFunction E Q) :
      HolomorphicModule.restrict (SheafOfModules.unit (holomorphicStructureSheaf E X)) j g = holomorphicRestrict j g := by
    change (show HolomorphicFunction E T from HolomorphicModule.restrict (SheafOfModules.unit (holomorphicStructureSheaf E X)) j g) = _
    ext x
    rfl
  choose W e hw c hrep using fun x : U ↦ Oka.Stein.Thickening.Generates.expand h.1 (le_rfl : U ≤ U) t x.val x.property
  have hc : U ≤ iSup W := by
    intro x hx
    exact le_iSup W ⟨x, hx⟩ (hw ⟨x, hx⟩)
  have hr (x : U) : (∑ i, (c x i : HolomorphicFunction E (W x)) • HolomorphicModule.restrict N (e x) (s i)) =
      HolomorphicModule.restrict N (e x) t := by
    have hh := hrep x
    change (∑ i, (c x i : HolomorphicFunction E (W x)) •
      HolomorphicModule.restrict N (e x) (s i)) = HolomorphicModule.restrict N (e x) t at hh
    exact hh
  have compat (x y : U) (i : I) :
      HolomorphicModule.restrict (SheafOfModules.unit (holomorphicStructureSheaf E X)) inf_le_left (c x i) =
        HolomorphicModule.restrict (SheafOfModules.unit (holomorphicStructureSheaf E X)) inf_le_right (c y i) := by
    let j : W x ⊓ W y ≤ U := inf_le_left.trans (e x)
    have hx := congrArg (HolomorphicModule.restrict N (inf_le_left : W x ⊓ W y ≤ W x)) (hr x)
    have hy := congrArg (HolomorphicModule.restrict N (inf_le_right : W x ⊓ W y ≤ W y)) (hr y)
    simp only [map_sum, map_smulₛₗ, restrict_restrict] at hx hy
    have hz : (∑ k, (holomorphicRestrict inf_le_left (c x k) -
        holomorphicRestrict inf_le_right (c y k)) • HolomorphicModule.restrict N j (s k)) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (hx.trans hy.symm)
    have hi := h.2 j hz i
    exact sub_eq_zero.mp (by simpa only [hres] using hi)
  choose g hg using fun i : I ↦ existsUnique_gluing
    (SheafOfModules.unit (holomorphicStructureSheaf E X)) W e hc (fun x ↦ c x i)
      (fun x y ↦ compat x y i)
  refine ⟨g, ?_⟩
  apply eq_of_locally_eq N W e hc
  intro x
  have hcoeff (i : I) : holomorphicRestrict (e x) (g i) = c x i := by
    simpa only [hres] using (hg i).1 x
  simpa only [map_sum, map_smulₛₗ, hcoeff] using hr x

theorem IsFreeTuple.span_eq_top (h : IsFreeTuple s) :
    Submodule.span (HolomorphicFunction E U) (Set.range s) = ⊤ := by
  apply top_unique
  intro t _
  obtain ⟨f, hf⟩ := h.exists_coeff t
  rw [← hf]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end HolomorphicModule

end ComplexGeometry
