module

public import ComplexGeometry.Manifold.Modification.FiniteCenterModification

/-!
# Cancellation of a modification against a continuous open map
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace IsModificationOffFinite

variable {E X Y T : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [TopologicalSpace T] {p : X → Y}

/-- A continuous map lifting the same map as an open lift agrees with it.
The second lift is not assumed to be open. -/
theorem eq_of_comp_eq_of_open (hp : IsModificationOffFinite E p) {f g : T → X}
    (hf : Continuous f) (ho : IsOpenMap f) (hg : Continuous g) (he : p ∘ f = p ∘ g) :
    f = g := by
  obtain ⟨S,σ,_,_,hr,hl,hd⟩ := hp.inverse
  apply Continuous.ext_on (hd.preimage ho) hf hg
  intro x hx
  obtain ⟨y,hy,hyx⟩ := hx
  have hy' : p (f x) = y := by rw [← hyx]; exact hr y hy
  have hz : p (g x) = y := (congrFun he x).symm.trans hy'
  have hgx := hl (g x) (hz.symm ▸ hy)
  rw [hz] at hgx
  exact hyx.symm.trans hgx

end IsModificationOffFinite

end ComplexGeometry
