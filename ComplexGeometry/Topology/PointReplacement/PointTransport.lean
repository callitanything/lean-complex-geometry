module

import ComplexGeometry.Topology.FiberBundle.Transport.ProductTransport
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberProductChart
public import ComplexGeometry.Topology.FiberBundle.Transport.FiberTransport

/-!
# Transport of individual points in a local product
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
  {p : C(X, B)} {U : Set B}

theorem FiberProductChart.nonempty_pointTransport
    (t : FiberProductChart p U F) (ho : IsOpen U) :
    Nonempty (FiberTransport (fun b (e : Unit → X) ↦ p (e ()) = b) U) := by
  obtain ⟨T⟩ := t.nonempty_transport ho F
  refine ⟨{ move := T.move, stay := ?_, continuousAt := ?_, preserve := ?_ }⟩
  · intro b hb e he w
    have hx : p (e ()) ∈ U := he ▸ hb
    let g : F → X := fun v ↦ (t.slice ⟨b, hb⟩ v).val
    let v := t.coord ⟨e (), hx⟩
    have hv : g v = e () := congrArg Subtype.val (t.slice_coord ⟨b, hb⟩ ⟨e (), hx⟩ he)
    have hs := T.stay b hb g (t.bijOn_slice ⟨b, hb⟩) v
    cases w
    simpa only [hv] using hs
  · intro b hb c hc e he w
    have hx : p (e ()) ∈ U := he ▸ hb
    let g : F → X := fun v ↦ (t.slice ⟨b, hb⟩ v).val
    let v := t.coord ⟨e (), hx⟩
    have hv : g v = e () := congrArg Subtype.val (t.slice_coord ⟨b, hb⟩ ⟨e (), hx⟩ he)
    have hs := T.continuousAt b hb c hc g (t.bijOn_slice ⟨b, hb⟩) v
    cases w
    simpa only [hv] using hs
  · intro b hb c hc e he
    have hx : p (e ()) ∈ U := he ▸ hb
    let g : F → X := fun v ↦ (t.slice ⟨b, hb⟩ v).val
    let v := t.coord ⟨e (), hx⟩
    have hv : g v = e () := congrArg Subtype.val (t.slice_coord ⟨b, hb⟩ ⟨e (), hx⟩ he)
    have hs := (T.preserve b hb c hc g (t.bijOn_slice ⟨b, hb⟩)).1 (mem_univ v)
    change p (T.move c (g v)) = c at hs
    change p (T.move c (e ())) = c
    simpa only [hv] using hs

end ComplexGeometry
