module

public import ComplexGeometry.Analysis.Hypersurface.Graph.GraphBranches
public import ComplexGeometry.Topology.Map.Finite.GraphsAt

/-!
# Graph germs of a family of roots with distinct values on a set accumulating at the center
-/

public section

open Function Filter Set SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped Topology

namespace ComplexGeometry

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : E}

theorem exists_graphBranches_of_roots {f : E → ℂ} {m : ℕ} [Finite ι] {g : ι → E → ℂ}
    (hg : ∀ i, AnalyticAt ℂ (g i) x)
    (hr : ∀ᶠ y in 𝓝 x, ∀ w : ℂ, w ^ m = f y ↔ ∃ i, w = g i y)
    (hi : ∃ᶠ y in 𝓝 x, Injective (fun i ↦ g i y)) (z : ℂ) :
    ∃ G : GraphBranches x z {p : E × ℂ | p.2 ^ m = f p.1} {i // g i x = z},
      ∀ i, G.branch i = g i.val := by
  let G : GraphBranches x z {p : E × ℂ | p.2 ^ m = f p.1} {i // g i x = z} :=
    { branch := fun i ↦ g i.val
      analytic := fun i ↦ hg i.val
      value := fun i ↦ i.property
      distinct := by
        intro i j hij
        obtain ⟨y, hyi, hye⟩ := (hi.and_eventually hij).exists
        exact Subtype.ext (hyi hye)
      support := by
        have ht : Tendsto (Prod.fst : E × ℂ → E) (𝓝 (x, z)) (𝓝 x) :=
          continuous_fst.continuousAt.tendsto
        have hroot := ht.eventually hr
        filter_upwards [hroot, eventually_graphs_through_point (fun i ↦ (hg i).continuousAt) z] with p hp hg'
        exact (hp p.2).trans hg' }
  exact ⟨G, fun _ ↦ rfl⟩

end ComplexGeometry
