module

public import ComplexGeometry.Manifold.Extension.Hartogs
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Descent of holomorphic functions over an exceptional set of codimension at least two
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} {X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace Y] [ChartedSpace F Y]
  {S : Set Y} {p : X → Y} {σ : Y → X}
  (hc : HasCodimTwoCharts F S) (hS : IsClosed S)
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  (hi : ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ σ Sᶜ)
  (hr : ∀ y ∈ Sᶜ, p (σ y) = y) (hd : Dense (σ '' Sᶜ))

include hc hS hp hi hr hd

theorem HasCodimTwoCharts.exists_descend {U : Set Y} (hU : IsOpen U)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {f : X → V} (hf : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,V) ∞ f (p ⁻¹' U)) :
    ∃ g : Y → V, ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,V) ∞ g U ∧ EqOn (g ∘ p) f (p ⁻¹' U) := by
  have ht : ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,V) ∞ (f ∘ σ) (U \ S) := by
    refine hf.comp (hi.mono ?_) ?_
    · exact fun _ h ↦ h.2
    intro y hy
    change p (σ y) ∈ U
    rw [hr _ hy.2]
    exact hy.1
  obtain ⟨g,hg,he,_⟩ := hc.exists_extension hS hU ht
  refine ⟨g,hg,?_⟩
  have ho := hU.preimage hp.continuous
  have ha := hg.comp hp.contMDiffOn (mapsTo_preimage p U)
  have hb : EqOn (g ∘ p) f ((p ⁻¹' U) ∩ (σ '' Sᶜ)) := by
    rintro _ ⟨h, y, hy, rfl⟩
    rw [mem_preimage,hr y hy] at h
    rw [comp_apply,hr y hy]
    exact he ⟨h,hy⟩
  exact hb.of_subset_closure ha.continuousOn hf.continuousOn inter_subset_left
    (hd.open_subset_closure_inter ho)

end ComplexGeometry
