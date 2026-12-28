module

public import ComplexGeometry.LineBundle.Log.LogClass
public import ANNS.ChapterII.CechLerayComparison

/-!
# Primitives of an additive logarithm class
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology ANNS.LineClass

namespace ComplexGeometry

namespace LineCocycle.LogAtlas

set_option backward.isDefEq.respectTransparency false

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  (u : L.LogAtlas)

theorem exists_primitive (h : u.holomorphicClass = 0) :
    ∃ g : M → M → ℂ, (∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (g i) ↑(u.U i)) ∧
      ∀ i j x, x ∈ u.U i → x ∈ u.U j → g j x - g i x = u.log i j x := by
  classical
  have hcl : cl u.cochain u.closed = 0 := by
    apply degree_one_inj (holomorphicAdditiveSheaf E M) u.iSup_eq_top
    change kappa (holomorphicAdditiveSheaf E M) 1 u.iSup_eq_top (cl u.cochain u.closed) = 0 at h
    simpa only [map_zero] using h
  obtain ⟨v, hv⟩ := (cl_zero_iff u.cochain u.closed).mp hcl
  let W (i : M) := meet (X := TopCat.of M) u.U (fun _ : Fin 1 ↦ i)
  have hW (i : M) : W i = u.U i := by
    ext x
    change (∀ l : Fin 1, x ∈ u.U ((fun _ : Fin 1 ↦ i) l)) ↔ x ∈ u.U i
    simp
  let g : M → M → ℂ := fun i x ↦
    if hx : x ∈ W i then (show HolomorphicFunction E (W i) from v (fun _ : Fin 1 ↦ i)) ⟨x, hx⟩ else 0
  have hg (i : M) (x : W i) : g i x.val =
      (show HolomorphicFunction E (W i) from v (fun _ : Fin 1 ↦ i)) x := by
    simp [g, x.property]
  refine ⟨g, ?_, ?_⟩
  · intro i x hx
    have hxW : x ∈ W i := hW i ▸ hx
    have he : (fun x : W i ↦ g i x.val) = (show HolomorphicFunction E (W i) from v (fun _ : Fin 1 ↦ i)) := by
      funext y
      exact hg i y
    have hh : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (g i) x := by
      apply (contMDiffAt_subtype_iff (x := (⟨x, hxW⟩ : W i))).mp
      rw [he]
      exact (show HolomorphicFunction E (W i) from v (fun _ : Fin 1 ↦ i)).contMDiff.contMDiffAt
    exact hh.contMDiffWithinAt
  · intro i j x hi hj
    let O := meet (X := TopCat.of M) u.U ![i,j]
    have hi' : O ≤ u.U i := fun _ hz ↦ hz 0
    have hj' : O ≤ u.U j := fun _ hz ↦ hz 1
    let y : O := ⟨x, by intro l; fin_cases l <;> assumption⟩
    have hh := congrArg (fun q : (holomorphicAdditiveSheaf E M).obj.obj (op O) ↦
      (show HolomorphicFunction E O from q) y) (delta_zero _ _ v i j hi' hj')
    rw [hv] at hh
    dsimp only [edge, point, part, res] at hh
    change u.log i j x =
      (show HolomorphicFunction E (W j) from v (fun _ : Fin 1 ↦ j)) ⟨x, hW j ▸ hj⟩ -
      (show HolomorphicFunction E (W i) from v (fun _ : Fin 1 ↦ i)) ⟨x, hW i ▸ hi⟩ at hh
    rw [hg i ⟨x, hW i ▸ hi⟩, hg j ⟨x, hW j ▸ hj⟩]
    exact hh.symm

end LineCocycle.LogAtlas

end ComplexGeometry
