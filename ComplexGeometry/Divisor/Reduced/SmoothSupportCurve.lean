module

import ComplexGeometry.Surface.Adjunction.SmoothCurveEuler
public import ComplexGeometry.Surface.Adjunction.RiemannRochSubgroup
import ComplexGeometry.Manifold.Embedding.EmbeddedDifferential
import ComplexGeometry.Manifold.Embedding.SliceAtlas

/-!
# Riemann–Roch and zero sets on the intrinsic curve of a smooth component
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} {ι κ τ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] (h : finrank ℂ E = 2)

namespace IsSmoothHypersurface

variable {S : Set X} (hS : IsSmoothHypersurface ℂ E S) (hc : IsConnected S)

include hc in
theorem line_mem_riemannRochSubgroup :
    (hS.line).picardClass ∈ PicardGroup.riemannRochSubgroup h := by
  let := hS.embeddedAtlas.chartedSpace
  let := hS.embeddedAtlas.isManifold
  let := isCompact_iff_compactSpace.mp hS.closed.isCompact
  let := isConnected_iff_connectedSpace.mp hc
  have hd : IsDefiningSection (hS.canonicalSection) (range (Subtype.val : S → X)) := by
    rw [Subtype.range_coe]
    exact hS.isDefiningSection
  exact hd.mem_riemannRochSubgroup h hS.embeddedAtlas.contMDiff_val
    Topology.IsEmbedding.subtypeVal hS.embeddedAtlas.injective_mfderiv_val

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
include hS hc in
theorem finite_inter_zeroSet {L : LineCocycle E X ι} {s : L.sections}
    (hn : ¬ ∀ x ∈ S, s.val x = 0) :
    (S ∩ {x | s.val x = 0}).Finite := by
  let := hS.embeddedAtlas.chartedSpace
  let := hS.embeddedAtlas.isManifold
  let := isCompact_iff_compactSpace.mp hS.closed.isCompact
  let := isConnected_iff_connectedSpace.mp hc
  let hi := hS.embeddedAtlas.contMDiff_val
  have he : L.pullbackSections hi s ≠ 0 := by
    intro he
    exact hn fun x hx ↦ congrFun (congrArg Subtype.val he) ⟨x,hx⟩
  have hf := (L.pullback hi).finite_zeroSet he
  exact (hf.image Subtype.val).subset fun x hx ↦ ⟨⟨x,hx.1⟩,hx.2,rfl⟩

end IsSmoothHypersurface

end ComplexGeometry
