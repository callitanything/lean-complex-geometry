module

public import ComplexGeometry.Fibration.Stein.CurveQuotientChart

/-!
# A complex curve structure on the quotient detected by scalar coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X Q : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Q] {q : X → Q}
  (hc : ∀ y : Q, ∃ a : OpenPartialHomeomorph Q ℂ, y ∈ a.source ∧ IsCurveQuotientChart E q a)

include hc

theorem isOpenMap_of_curve_quotient_charts : IsOpenMap q := by
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha,U,hU,_,ho⟩ := hc (q x)
  let g := fun u : U ↦ a (q u.val)
  have hi := ho ((Subtype.val : U → X) ⁻¹' S) (hS.preimage continuous_subtypeVal)
  have hm : a (q x) ∈ g '' ((Subtype.val : U → X) ⁻¹' S) :=
    ⟨⟨x,hU.subset ha⟩,hx,rfl⟩
  refine mem_of_superset (inter_mem ((a.continuousAt ha).preimage_mem_nhds (hi.mem_nhds hm))
    (a.open_source.mem_nhds ha)) ?_
  rintro y ⟨⟨u,hu,he⟩,hy⟩
  exact ⟨u.val,hu,a.injOn (hU.symm.subset u.property) hy he⟩

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ,E) ∞ X]
  [SecondCountableTopology X] (d : E ≃ₗ[ℂ] D × ℂ) (hs : Surjective q)

include d hs in
theorem exists_atlas_of_curve_quotient_charts (hq : Continuous q) :
    ∃ _ : ChartedSpace ℂ Q, IsManifold 𝓘(ℂ) ∞ Q ∧ ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q := by
  choose a ha h using hc
  let c : ChartedSpace ℂ Q :=
    { atlas := range a
      chartAt := a
      mem_chart_source := ha
      chart_mem_atlas := fun y ↦ ⟨y,rfl⟩ }
  refine ⟨c,?_,?_⟩
  · apply isManifold_of_contDiffOn 𝓘(ℂ) ∞ Q
    intro e e' he he'
    obtain ⟨y,rfl⟩ := he
    obtain ⟨z,rfl⟩ := he'
    simpa using IsCurveQuotientChart.contDiffOn_transition d hs (h y) (h z)
  · intro x
    rw [contMDiffAt_iff_target]
    exact ⟨hq.continuousAt,(h (q x)).contMDiffAt (ha (q x))⟩

end ComplexGeometry
