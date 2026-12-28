module

public import ComplexGeometry.LineBundle.Section.Differential.Multiplicity
public import ComplexGeometry.LineBundle.Section.AssociatedSections

/-!
# Orders and point multiplicities under holomorphic pullback
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

theorem orderAlong_congr (s : L.sections) {c d : ℂ → X} (he : c =ᶠ[𝓝 0] d) :
    L.orderAlong s c = L.orderAlong s d := by
  rw [orderAlong,orderAlong,he.eq_of_nhds]
  exact curveOrderAt_congr (he.fun_comp _)

variable {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] {f : Y → X}
  (hf : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ f)

theorem orderAlong_pullback (s : L.sections) (c : ℂ → Y) :
    (L.pullback hf).orderAlong (L.pullbackSections hf s) c =
      L.orderAlong s (f ∘ c) := rfl

theorem multiplicityAt_le_pullback (s : L.sections) (y : Y) :
    L.multiplicityAt s (f y) ≤ (L.pullback hf).multiplicityAt (L.pullbackSections hf s) y := by
  obtain ⟨c,hc,h,ht⟩ := exists_orderAlong_eq_multiplicityAt (L.pullbackSections hf s) y
  rw [← ht, orderAlong_pullback, ← hc]
  exact multiplicityAt_le_orderAlong s ((hf _).comp 0 h)

theorem multiplicityAt_pullback_of_localDiffeomorphAt (s : L.sections) {y : Y}
    (hl : IsLocalDiffeomorphAt 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ f y) :
    (L.pullback hf).multiplicityAt (L.pullbackSections hf s) y = L.multiplicityAt s (f y) := by
  refine le_antisymm ?_ (multiplicityAt_le_pullback hf s y)
  obtain ⟨c,h0,hc,he⟩ := exists_orderAlong_eq_multiplicityAt s (f y)
  have hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,F) ∞ (hl.localInverse ∘ c) 0 :=
    (show ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ hl.localInverse (c 0) from
      h0.symm ▸ hl.contMDiffAt_localInverse).comp 0 hc
  have hd0 : (hl.localInverse ∘ c) 0 = y := by
    rw [comp_apply,h0,hl.localInverse_left_inv hl.localInverse_mem_target]
  have he' : f ∘ hl.localInverse ∘ c =ᶠ[𝓝 0] c := by
    have hh : c 0 ∈ hl.localInverse.source := h0.symm ▸ hl.localInverse_mem_source
    filter_upwards [hc.continuousAt.eventually
      (hl.localInverse.open_source.mem_nhds hh)] with t ht
    exact hl.localInverse_right_inv ht
  have h := multiplicityAt_le_orderAlong (L.pullbackSections hf s) hd
  rwa [hd0,orderAlong_pullback,orderAlong_congr s he',he] at h

end LineCocycle

end ComplexGeometry
