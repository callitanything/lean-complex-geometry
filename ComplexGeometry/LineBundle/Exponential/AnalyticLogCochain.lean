module

public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology

/-!
# Local functions of an additive holomorphic Čech cocycle
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology ANNS.LineClass

namespace ComplexGeometry

namespace HolomorphicCech

variable {E : Type*} {M I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {U : I → Opens M}
  (z : A (holomorphicAdditiveSheaf E M) U 1)

open scoped Classical in
def transition (i j : I) (x : M) : ℂ :=
  if hx : x ∈ meet (X := TopCat.of M) U ![i,j] then
    (show HolomorphicFunction E (meet (X := TopCat.of M) U ![i,j] : Opens M) from
      z ![i,j]) ⟨x, hx⟩
  else 0

theorem transition_apply (t : Fin 2 → I) (x : meet (X := TopCat.of M) U t) :
    transition z (t 0) (t 1) x.val =
      (show HolomorphicFunction E (meet (X := TopCat.of M) U t : Opens M) from z t) x := by
  obtain ⟨i, j, rfl⟩ : ∃ i j, t = ![i,j] :=
    ⟨t 0, t 1, by funext l; fin_cases l <;> rfl⟩
  simp [transition, x.property]
  congr 1

theorem regular_transition (i j : I) :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (transition z i j) (↑(U i) ∩ ↑(U j)) := by
  let W := meet (X := TopCat.of M) U ![i,j]
  let g : HolomorphicFunction E W := z ![i,j]
  have he : (fun x : W ↦ transition z i j x.val) = g := by
    funext x
    exact transition_apply z ![i,j] x
  intro x hx
  have hxW : x ∈ W := by
    intro k
    fin_cases k
    · exact hx.1
    · exact hx.2
  have hh : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (transition z i j) x := by
    apply (contMDiffAt_subtype_iff (x := (⟨x, hxW⟩ : W))).mp
    rw [he]
    exact g.contMDiff.contMDiffAt
  exact hh.contMDiffWithinAt

theorem transition_add (hz : d (holomorphicAdditiveSheaf E M) U 1 z = 0)
    (i j k : I) (x : M) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    transition z i j x + transition z j k x = transition z i k x := by
  let W := meet (X := TopCat.of M) U ![i,j,k]
  have hi' : W ≤ U i := fun _ hx ↦ hx 0
  have hj' : W ≤ U j := fun _ hx ↦ hx 1
  have hk' : W ≤ U k := fun _ hx ↦ hx 2
  let y : W := ⟨x, by intro l; fin_cases l <;> assumption⟩
  have h := congrArg (fun q : (holomorphicAdditiveSheaf E M).obj.obj (op W) ↦
    (show HolomorphicFunction E W from q) y)
    (ANNS.ChapterII.OrderedCech.delta_one _ _ z i j k hi' hj' hk')
  rw [hz] at h
  change (0 : ℂ) = _ at h
  have hij : x ∈ meet (X := TopCat.of M) U ![i,j] := by
    intro l
    fin_cases l
    · exact hi
    · exact hj
  have hjk : x ∈ meet (X := TopCat.of M) U ![j,k] := by
    intro l
    fin_cases l
    · exact hj
    · exact hk
  have hik : x ∈ meet (X := TopCat.of M) U ![i,k] := by
    intro l
    fin_cases l
    · exact hi
    · exact hk
  change (0 : ℂ) = (show HolomorphicFunction E _ from z ![j,k]) ⟨x, hjk⟩ -
      (show HolomorphicFunction E _ from z ![i,k]) ⟨x, hik⟩ +
      (show HolomorphicFunction E _ from z ![i,j]) ⟨x, hij⟩ at h
  have eij : transition z i j x = (show HolomorphicFunction E _ from z ![i,j]) ⟨x, hij⟩ :=
    transition_apply z ![i,j] ⟨x, hij⟩
  have ejk : transition z j k x = (show HolomorphicFunction E _ from z ![j,k]) ⟨x, hjk⟩ :=
    transition_apply z ![j,k] ⟨x, hjk⟩
  have eik : transition z i k x = (show HolomorphicFunction E _ from z ![i,k]) ⟨x, hik⟩ :=
    transition_apply z ![i,k] ⟨x, hik⟩
  rw [eij, ejk, eik]
  linear_combination -h

end HolomorphicCech

end ComplexGeometry
