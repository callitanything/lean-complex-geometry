module

import ComplexGeometry.Fibration.BaseChange.Root.RootSheetValues
import ComplexGeometry.Analysis.Hypersurface.Graph.PowerGraphs
public import ComplexGeometry.Analysis.Hypersurface.Graph.GraphBranches
public import ComplexGeometry.Fibration.BaseChange.Root.RootSheetGerm

/-!
# The graphs through a point of the power base change indexed by its preimages
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)
  [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℂ E]
  {x : M} (hn : ∃ᶠ y in 𝓝 x, f y ≠ 0)

omit [NormedSpace ℂ E] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℂ E] in
include hn in
theorem frequently_ne_zero_in_chart :
    ∃ᶠ a in 𝓝 (chartAt E x x), f ((chartAt E x).symm a) ≠ 0 := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  rw [← e.map_nhds_eq hx, frequently_map]
  exact (hn.and_eventually (e.open_source.mem_nhds hx)).mono fun y ⟨hy, hys⟩ ↦
    by
      change f (e.symm (e y)) ≠ 0
      simpa only [e.left_inv hys] using hy

include hn in
theorem exists_graphBranches (z : ℂ) :
    ∃ G : GraphBranches (chartAt E x x) z
        {p : E × ℂ | p.2 ^ D.multiplicity = f ((chartAt E x).symm p.1)} (D.Branch x z),
      ∀ i, G.branch i = D.branchAt x i.val := by
  let : Finite (D.Sheet x) := D.finite_sheet x
  have hfreq : ∃ᶠ a in 𝓝 (chartAt E x x), Injective (fun i ↦ D.branchAt x i a) := by
    exact ((frequently_ne_zero_in_chart (E := E) hn).and_eventually (D.eventually_branchAt x)).mono
      fun a ⟨ha, hb⟩ ↦ hb.2 ha
  have hG := exists_graphBranches_of_roots (D.analyticAt_branchAt x)
    ((D.eventually_branchAt x).mono fun a ha ↦ ha.1) hfreq z
  let k : D.Branch x z ≃ {i : D.Sheet x // D.branchAt x i (chartAt E x x) = z} :=
    Equiv.subtypeEquivRight (fun i ↦ by rw [D.branchAt_center])
  obtain ⟨G, hG⟩ := hG
  let H : GraphBranches (chartAt E x x) z
      {p : E × ℂ | p.2 ^ D.multiplicity = f ((chartAt E x).symm p.1)} (D.Branch x z) :=
    { branch := fun i ↦ G.branch (k i)
      analytic := fun i ↦ G.analytic (k i)
      value := fun i ↦ G.value (k i)
      distinct := fun i j h ↦ k.injective (G.distinct (k i) (k j) h)
      support := by
        filter_upwards [G.support] with p hp
        rw [hp]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨k.symm i, by simpa only [Equiv.apply_symm_apply] using hi⟩
        · rintro ⟨i, hi⟩
          exact ⟨k i, hi⟩ }
  refine ⟨H, ?_⟩
  intro i
  exact hG (k i)

end RootPresentation

end ComplexGeometry
