module

public import ComplexGeometry.LineBundle.Log.LogPrimitive

/-!
# Vanishing of the holomorphic class of a logarithmic coboundary
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle.LogAtlas

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  (u : L.LogAtlas)

set_option backward.isDefEq.respectTransparency false in
theorem holomorphicClass_eq_zero_of_primitive (g : M → M → ℂ)
    (hg : ∀ i, ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (g i) ↑(u.U i))
    (he : ∀ i j x, x ∈ u.U i → x ∈ u.U j → g j x - g i x = u.log i j x) :
    u.holomorphicClass = 0 := by
  let v : A (holomorphicAdditiveSheaf E M) u.U 0 := fun t ↦
    (⟨fun x ↦ g (t 0) x.val, by
      exact (hg (t 0)).comp_contMDiff contMDiff_subtypeVal (fun x ↦ x.property 0)
    ⟩ : HolomorphicFunction E (meet (X := TopCat.of M) u.U t : Opens M))
  have hv : d (holomorphicAdditiveSheaf E M) u.U 0 v = u.cochain := by
    funext t
    obtain ⟨i, j, rfl⟩ : ∃ i j, t = ![i, j] :=
      ⟨t 0, t 1, by funext l; fin_cases l <;> rfl⟩
    let W := meet (X := TopCat.of M) u.U ![i, j]
    have hi : W ≤ u.U i := fun _ hx ↦ hx 0
    have hj : W ≤ u.U j := fun _ hx ↦ hx 1
    change (_ : HolomorphicFunction E W) = _
    ext x
    have hd := congrArg (fun q : (holomorphicAdditiveSheaf E M).obj.obj (op W) ↦
      (show HolomorphicFunction E W from q) x) (delta_zero _ _ v i j hi hj)
    change (show HolomorphicFunction E W from
      d (holomorphicAdditiveSheaf E M) u.U 0 v ![i, j]) x = _ at hd
    rw [hd]
    change g j x.val - g i x.val = u.log i j x.val
    exact he i j x.val (hi x.property) (hj x.property)
  have hz : cl u.cochain u.closed = 0 := (cl_zero_iff u.cochain u.closed).mpr ⟨v, hv⟩
  change kappa (holomorphicAdditiveSheaf E M) 1 u.iSup_eq_top (cl u.cochain u.closed) = 0
  rw [hz, map_zero]

end LineCocycle.LogAtlas

end ComplexGeometry
