module

public import ComplexGeometry.Divisor.Residual.ResidualRestriction
public import ComplexGeometry.Manifold.Open.OpenRestriction

/-!
# Restriction of residual sections between two ambient opens
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {U V : Opens M} {t : HolomorphicFunction E V} {s : L.sectionsOn V}

theorem IsResidual.restrictSections (h : IsResidual t s) (hd : Dense {x | t x ≠ 0})
    (i : U ≤ V) (hi : ∀ x : V, t x = 0 → x.val ∈ U) :
    IsResidual (holomorphicPullback (contMDiff_inclusion i) t) (L.restrictSections i s) := by
  constructor
  · obtain ⟨n, hn⟩ := h.bounded
    exact ⟨n, hn.pullback (contMDiff_inclusion i)⟩
  · intro hh
    let W : Opens V := ⟨{z : V | z.val ∈ U}, U.isOpen.preimage continuous_subtypeVal⟩
    have hw : ∀ x : V, t x = 0 → x ∈ W := hi
    have hr := h.toOpen hd hw
    apply hr.maximal
    let f : W → U := fun z ↦ ⟨z.val.val, z.property⟩
    have hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f := by
      apply (ContMDiff.subtypeVal_comp_iff U f).mp
      change ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun z : W ↦ z.val.val)
      exact (contMDiff_subtypeVal (U := V)).comp (contMDiff_subtypeVal (U := W))
    exact hh.pullback hf

end ComplexGeometry.LineCocycle
