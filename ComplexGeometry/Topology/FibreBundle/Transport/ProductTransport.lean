module

public import ComplexGeometry.Topology.FibreBundle.LocalProduct.FibreProductChart
public import ComplexGeometry.Topology.FibreBundle.Transport.FibreTransport

/-!
# Transport in a product chart
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
  {p : C(X, B)} {U : Set B}

/-- Moving a point without changing its coordinate transports every bijective
parametrization of one fibre to a bijective parametrization of another. -/
theorem FibreProductChart.nonempty_transport (t : FibreProductChart p U F) (ho : IsOpen U)
    (G : Type) :
    Nonempty (FibreTransport (fun b (e : G → X) ↦ BijOn e univ (p ⁻¹' {b})) U) := by
  classical
  let move : B → X → X := fun c x ↦
    if hc : c ∈ U then
      if hx : p x ∈ U then (t.slice ⟨c, hc⟩ (t.coord ⟨x, hx⟩)).val else x
    else x
  have hmove (c : B) (x : X) (hc : c ∈ U) (hx : p x ∈ U) :
      move c x = (t.slice ⟨c, hc⟩ (t.coord ⟨x, hx⟩)).val := by
    simp [move, hc, hx]
  have hmap (b c : B) (hb : b ∈ U) (hc : c ∈ U) :
      BijOn (move c) (p ⁻¹' {b}) (p ⁻¹' {c}) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hp : p x = b := hx
      have hpx : p x ∈ U := hp ▸ hb
      rw [hmove c x hc hpx]
      exact t.proj_slice ⟨c, hc⟩ _
    · intro x hx y hy hxy
      have hpx : p x ∈ U := (show p x = b from hx) ▸ hb
      have hpy : p y ∈ U := (show p y = b from hy) ▸ hb
      rw [hmove c x hc hpx, hmove c y hc hpy] at hxy
      have hs : t.slice ⟨c, hc⟩ (t.coord ⟨x, hpx⟩) =
          t.slice ⟨c, hc⟩ (t.coord ⟨y, hpy⟩) := Subtype.ext hxy
      have ht : t.coord ⟨x, hpx⟩ = t.coord ⟨y, hpy⟩ := by
        simpa using congrArg t.coord hs
      have hsx := t.slice_coord ⟨b, hb⟩ ⟨x, hpx⟩ (show p x = b from hx)
      have hsy := t.slice_coord ⟨b, hb⟩ ⟨y, hpy⟩ (show p y = b from hy)
      exact congrArg Subtype.val (hsx.symm.trans ((congrArg (t.slice ⟨b, hb⟩) ht).trans hsy))
    · intro y hy
      have hpy : p y ∈ U := (show p y = c from hy) ▸ hc
      let w : F := t.coord ⟨y, hpy⟩
      let x : X := (t.slice ⟨b, hb⟩ w).val
      have hpx : p x ∈ U := by rw [t.proj_slice]; exact hb
      refine ⟨x, t.proj_slice ⟨b, hb⟩ w, ?_⟩
      rw [hmove c x hc hpx]
      have hx : (⟨x, hpx⟩ : ↥(p ⁻¹' U)) = t.slice ⟨b, hb⟩ w := Subtype.ext rfl
      rw [hx, t.coord_slice]
      exact congrArg Subtype.val (t.slice_coord ⟨c, hc⟩ ⟨y, hpy⟩ (show p y = c from hy))
  refine ⟨{
    move := move
    stay := ?_
    continuousAt := ?_
    preserve := ?_ }⟩
  · intro b hb e he w
    have hx : p (e w) = b := he.1 (mem_univ w)
    have hU : p (e w) ∈ U := hx ▸ hb
    rw [hmove b (e w) hb hU]
    exact congrArg Subtype.val (t.slice_coord ⟨b, hb⟩ ⟨e w, hU⟩ hx)
  · intro b hb c hc e he w
    have hx : p (e w) = b := he.1 (mem_univ w)
    have hU : p (e w) ∈ U := hx ▸ hb
    let W : Set (B × X) := {q | q.1 ∈ U ∧ p q.2 ∈ U}
    have hW : IsOpen W := (ho.preimage continuous_fst).inter
      (ho.preimage (p.continuous.comp continuous_snd))
    let f : W → X := fun q ↦
      (t.e.symm (⟨q.val.1, q.property.1⟩,
        t.coord ⟨q.val.2, q.property.2⟩)).val
    have hf : Continuous f := by
      dsimp [f, FibreProductChart.coord]
      fun_prop
    have hcont : ContinuousOn (uncurry move) W := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      convert hf using 1
      funext q
      exact hmove q.val.1 q.val.2 q.property.1 q.property.2
    exact hcont.continuousAt (hW.mem_nhds ⟨hc, hU⟩)
  · intro b hb c hc e he
    exact (hmap b c hb hc).comp he

end ComplexGeometry
