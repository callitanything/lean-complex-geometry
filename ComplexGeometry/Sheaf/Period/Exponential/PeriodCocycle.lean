module

public import ComplexGeometry.Topology.Lattice.DiscretePeriod
public import ANNS.ChapterII.TransitionEdges

/-!
# The locally constant cocycle of the differences of local lifts
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.ChapterII

namespace ComplexGeometry

variable {X : TopCat.{0}} {P : Type} [AddCommGroup P] {ι : Type} {U : ι → Opens X}
  {L : Submodule ℤ ℂ} [DiscreteTopology L] (k : P →+ ℂ)

theorem exists_period_cocycle (hinj : Function.Injective k)
    (hk : ∀ z ∈ L, ∃ a, k a = z) (g : ∀ i, U i → ℂ) (hg : ∀ i, Continuous (g i))
    (hL : ∀ (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j),
      g j ⟨x, hj⟩ - g i ⟨x, hi⟩ ∈ L) :
    ∃ z : A (GX X P) U 1, d (GX X P) U 1 z = 0 ∧
      ∀ (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j),
        k (Transition.value z i j x) = g j ⟨x, hj⟩ - g i ⟨x, hi⟩ := by
  let f (t : Fin 2 → ι) (x : meet U t) : ℂ :=
    g (t 1) ⟨x.val, x.property 1⟩ - g (t 0) ⟨x.val, x.property 0⟩
  have hf (t : Fin 2 → ι) : Continuous (f t) := by
    exact ((hg (t 1)).comp (continuous_subtypeVal.subtype_mk _)).sub
      ((hg (t 0)).comp (continuous_subtypeVal.subtype_mk _))
  have hl (t : Fin 2 → ι) (x : meet U t) : f t x ∈ L :=
    hL (t 0) (t 1) x.val (x.property 0) (x.property 1)
  choose v hv he using fun t ↦ exists_locallyConstant_period k hk (hf t) (hl t)
  let z : A (GX X P) U 1 := fun t ↦ ⟨v t, hv t⟩
  have hz (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      k (Transition.value z i j x) = g j ⟨x, hj⟩ - g i ⟨x, hi⟩ := by
    have hx : x ∈ meet U ![i, j] := by
      intro r
      fin_cases r <;> assumption
    have hv := Transition.value_eq z ![i, j] ⟨x, hx⟩
    change Transition.value z i j x = v ![i, j] ⟨x, hx⟩ at hv
    rw [hv]
    exact he ![i, j] ⟨x, hx⟩
  refine ⟨z, ?_, hz⟩
  apply Transition.closed_of_add
  intro i j l x hi hj hl
  apply hinj
  rw [map_add, hz i j x hi hj, hz j l x hj hl, hz i l x hi hl]
  abel

end ComplexGeometry
