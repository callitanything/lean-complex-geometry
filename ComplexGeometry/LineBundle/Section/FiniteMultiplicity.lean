module

public import ComplexGeometry.LineBundle.Section.Differential.Multiplicity
public import ComplexGeometry.LineBundle.Section.Restriction
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# Finite multiplicity and the absence of open zero sets
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {L : LineCocycle E X ι} {K : LineCocycle E X κ} {s : L.sections}

theorem multiplicityAt_ne_top_of_dense (hd : Dense {x | s.val x ≠ 0}) (x : X) :
    L.multiplicityAt s x ≠ ⊤ := by
  let := ChartedSpace.locallyPathConnectedSpace E X
  let U : Opens X := ⟨connectedComponent x,isOpen_connectedComponent⟩
  let := (show ConnectedSpace U from isConnected_iff_connectedSpace.mp isConnected_connectedComponent)
  let a : U := ⟨x,mem_connectedComponent⟩
  have hs : L.toOpen U s ≠ 0 := by
    obtain ⟨y,hy,h⟩ := hd.inter_open_nonempty U U.isOpen ⟨x,a.property⟩
    intro he
    exact h (congrFun (congrArg Subtype.val he) ⟨y,hy⟩)
  obtain ⟨c,h₀,hc,h⟩ := exists_orderAlong_ne_top hs a
  have hp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ (Subtype.val ∘ c) 0 :=
    contMDiff_subtypeVal.contMDiffAt.comp 0 hc
  have hm := multiplicityAt_le_orderAlong s hp
  have he : (Subtype.val ∘ c) 0 = x := congrArg Subtype.val h₀
  rw [he] at hm
  exact (hm.trans_lt (lt_top_iff_ne_top.mpr h)).ne

theorem dense_nonzero_iff_multiplicityAt_ne_top :
    Dense {x | s.val x ≠ 0} ↔ ∀ x : X, L.multiplicityAt s x ≠ ⊤ := by
  refine ⟨multiplicityAt_ne_top_of_dense,?_⟩
  intro h x
  obtain ⟨c,rfl,hc,he⟩ := exists_orderAlong_eq_multiplicityAt s x
  apply mem_closure_iff_frequently.mpr
  intro hz
  exact h _ (he.symm.trans ((orderAlong_eq_top hc.continuousAt).mpr
    (hc.continuousAt.eventually (hz.mono fun y hy ↦ not_not.mp hy))))

end LineCocycle

end ComplexGeometry
