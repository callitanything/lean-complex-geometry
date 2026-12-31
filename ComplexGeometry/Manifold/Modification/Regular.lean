module

public import ComplexGeometry.Manifold.Modification.FiniteCenterModification
public import ComplexGeometry.Manifold.Covering.Lift.LocalLift

/-!
# Regular singleton fibers of a modification with finite center
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace IsModificationOffFinite

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace E Y] [T1Space Y]
  {f : X → Y} (h : IsModificationOffFinite E f)

include h

theorem dense_regular_singleton :
    Dense {x | f ⁻¹' {f x} ⊆ {x} ∧ IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ f x} := by
  obtain ⟨S,σ,hS,hσ,hr,hl,hd⟩ := h.inverse
  apply hd.mono
  rintro _ ⟨y,hy,rfl⟩
  have hx : f (σ y) ∈ Sᶜ := (hr y hy).symm ▸ hy
  refine ⟨?_,?_⟩
  · intro x he
    change f x = f (σ y) at he
    exact (hl x (he.symm ▸ hx)).symm.trans ((congrArg σ he).trans (hl _ hx))
  · apply isLocalDiffeomorphAt_of_lift (f := f) (x := σ y) (hσ ⟨_,hx⟩)
      ((Diffeomorph.refl 𝓘(ℂ,E) X ∞).isLocalDiffeomorph _) (h.holomorphic _).continuousAt
    filter_upwards [(h.holomorphic _).continuousAt.preimage_mem_nhds
      (hS.isClosed.isOpen_compl.mem_nhds hx)] with x hx'
    exact hl x hx'

theorem exists_regular_singleton (y : Y) :
    ∃ x, Joined (f x) y ∧ f ⁻¹' {f x} ⊆ {x} ∧ Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) f x) := by
  obtain ⟨w,rfl⟩ := h.surjective y
  have := ChartedSpace.locallyPathConnectedSpace E X
  obtain ⟨x,hx',hx⟩ := h.dense_regular_singleton.inter_open_nonempty
    (pathComponent w) (IsOpen.pathComponent w) ⟨w,Joined.refl w⟩
  exact ⟨x,(Joined.map hx' h.holomorphic.continuous).symm,hx.1,
    (hx.2.mfderivToContinuousLinearEquiv (by simp)).bijective⟩

end IsModificationOffFinite

end ComplexGeometry
