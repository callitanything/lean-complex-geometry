module

import ComplexGeometry.Sheaf.Fiber.Reduced.SmoothFiberScalar
import ComplexGeometry.Sheaf.Module.Tuple.TupleExpansion
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple

/-!
# The values of a local basis span every image of evaluation at the point
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage LineCocycle

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)
  {D : Opens B} (hb : b ∈ D)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F ↥(p ⁻¹' {b})]
  (hi : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (Subtype.val : ↥(p ⁻¹' {b}) → M))

variable {I : Type} [Fintype I] {s : I → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) D}
  (hs : HolomorphicModule.IsFreeTuple s)

include hs

set_option backward.isDefEq.respectTransparency false in
theorem holomorphicFirstGerm_mem_span {V : Opens B} (hv : b ∈ V)
    (t : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) V) :
    (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hv t ∈
      Submodule.span ℂ (Set.range (fun i ↦
        (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb (s i))) := by
  classical
  let W : Opens B := D ⊓ V
  have hw : b ∈ W := ⟨hb, hv⟩
  let e := holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)
  obtain ⟨f, hf⟩ := (hs.restrict (inf_le_left : W ≤ D)).exists_coeff
    (HolomorphicModule.restrict (holomorphicFirstDirectImage hp) (inf_le_right : W ≤ V) t)
  have ht := e.res (inf_le_right : W ≤ V) hw t
  rw [← ht]
  change e.app hw (HolomorphicModule.restrict (holomorphicFirstDirectImage hp) (inf_le_right : W ≤ V) t) ∈ _
  rw [← hf, map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [holomorphicFirstGerm_smul hp b hw hi]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨i, ?_⟩
  exact (e.res (inf_le_left : W ≤ D) hw (s i)).symm

end ComplexGeometry
