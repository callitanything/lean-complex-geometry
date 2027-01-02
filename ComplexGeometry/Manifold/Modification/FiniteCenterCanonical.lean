module

public import ComplexGeometry.Manifold.Modification.FiniteCenterModification
public import ComplexGeometry.Manifold.Canonical.Ring.RingPullback
import ComplexGeometry.Manifold.Extension.DiscreteHartogs
import ComplexGeometry.Manifold.Modification.Basic

/-!
# Canonical sections for a modification with finite center
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace IsModificationOffFinite

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y]
  {f : X → Y}
  [T1Space Y] (H : IsModificationOffFinite E f)

include H in
theorem exists_partialDiffeomorph :
    ∃ (S : Set Y) (D : PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) X Y ∞),
      S.Finite ∧ (D : X → Y) = f ∧ D.source = f ⁻¹' Sᶜ ∧ D.target = Sᶜ ∧ Dense D.source := by
  obtain ⟨S,σ,hS,hσ,hr,hl,hd⟩ := H.inverse
  let D : PartialDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) X Y ∞ :=
    { toFun := f
      invFun := σ
      source := f ⁻¹' Sᶜ
      target := Sᶜ
      map_source' := fun _ h ↦ h
      map_target' := fun y h ↦ show f (σ y) ∈ Sᶜ from (hr y h).symm ▸ h
      left_inv' := fun x h ↦ hl x h
      right_inv' := fun y h ↦ hr y h
      open_source := hS.isClosed.isOpen_compl.preimage H.holomorphic.continuous
      open_target := hS.isClosed.isOpen_compl
      contMDiffOn_toFun := H.holomorphic.contMDiffOn
      contMDiffOn_invFun := hσ.contMDiffOn }
  refine ⟨S,D,hS,rfl,rfl,rfl,hd.mono ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact D.map_target hy

variable [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ,E) ∞ Y] [FiniteDimensional ℂ E]
  (h : 2 ≤ Module.finrank ℂ E)

include h H

theorem pluricanonicalPullback_bijective (n : ℕ) :
    Bijective (pluricanonicalPullback H.holomorphic n) := by
  obtain ⟨S,σ,hS,hσ,hr,_,hd⟩ := H.inverse
  exact (HasCodimTwoCharts.of_isDiscrete h hS.isDiscrete).pluricanonicalPullback_bijective
    hS.isClosed H.holomorphic hσ hr hd n

theorem canonicalRingPullback_bijective :
    Bijective (canonicalRingPullback H.holomorphic) := by
  obtain ⟨S,σ,hS,hσ,hr,_,hd⟩ := H.inverse
  exact (HasCodimTwoCharts.of_isDiscrete h hS.isDiscrete).canonicalRingPullback_bijective
    hS.isClosed H.holomorphic hσ hr hd

theorem plurigenus_eq (n : ℕ) :
    plurigenus E X n = plurigenus E Y n := by
  obtain ⟨S,σ,hS,hσ,hr,_,hd⟩ := H.inverse
  exact (HasCodimTwoCharts.of_isDiscrete h hS.isDiscrete).plurigenus_eq
    hS.isClosed H.holomorphic hσ hr hd n

theorem kodairaDimension_eq :
    kodairaDimension E X = kodairaDimension E Y := by
  obtain ⟨S,σ,hS,hσ,hr,_,hd⟩ := H.inverse
  exact (HasCodimTwoCharts.of_isDiscrete h hS.isDiscrete).kodairaDimension_eq
    hS.isClosed H.holomorphic hσ hr hd

end IsModificationOffFinite

end ComplexGeometry
