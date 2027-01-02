module

import ComplexGeometry.Surface.Intersection.Twisted.LocalComplement
public import ComplexGeometry.Surface.Intersection.Twisted.Area
public import ComplexGeometry.Surface.Intersection.Twisted.Cutoff

/-!
# A continuous complement away from the zeros of a field
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

variable {X ι : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (L : LineCocycle E X ι)
open Bundle TopologicalSpace

variable (e : E ≃ₗ[ℂ] ℂ × ℂ)

/-- A complement in the determinant-twisted line, invertible away from the original zeros. -/
theorem exists_complement [CompactSpace X] [T2Space X] (V : X → E)
    (hv : InCore (vectorCore L) V) :
    ∃ W : X → E, InCore (vectorCore (otherLine L)) W ∧
      ∀ y, V y ≠ 0 → surfaceArea e (V y) (W y) ≠ 0 := by
  let Y := vectorCore L
  choose c hc _ hs hb using fun x ↦
    exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton
      (Y.isOpen_baseSet x) (singleton_subset_iff.mpr (Y.mem_baseSet_at x))
  choose w hw hp using fun x ↦ local_complement L e V hv x (c x) (hs x) (fun y ↦ (hb x y).1)
  have hm (x : X) : {y | c x y ≠ 0} ∈ 𝓝 x := by
    have hx : c x x ≠ 0 := by rw [hc x (mem_singleton x)]; exact one_ne_zero
    exact (c x).continuous.continuousAt.eventually_ne hx
  obtain ⟨s,_,hs'⟩ := isCompact_univ.elim_nhds_subcover
    (fun x ↦ {y | c x y ≠ 0}) (fun x _ ↦ hm x)
  refine ⟨_,inCore_sum _ hw s,?_⟩
  intro y hy
  obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (hs' (mem_univ y))
  have hpos : 0 < (surfaceArea e (V y) (∑ j ∈ s, w j y)).re := by
    rw [map_sum, Complex.re_sum]
    exact Finset.sum_pos' (fun j _ ↦ (hp j y).1) ⟨x,hx,(hp x y).2 hxy hy⟩
  exact fun he ↦ (ne_of_gt hpos) (congrArg Complex.re he)

end ComplexGeometry.SurfaceIndex
