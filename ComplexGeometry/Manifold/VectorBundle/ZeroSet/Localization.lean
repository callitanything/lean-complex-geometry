module

public import TauCeti.Topology.FiberBundle.Pullback
public import TauCeti.Topology.Homotopy.Isotopy.Homogeneity
public import TauCeti.Topology.VectorBundle.HomotopyInvariance

/-!
# Moving a zero set into a prescribed open patch
-/

@[expose] public noncomputable section

open Set Bundle TauCeti
open scoped Topology
namespace ComplexGeometry.SurfaceAnalysis

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {E : M → Type*} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
  [∀ y, TopologicalSpace (E y)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  [∀ y, IsTopologicalAddGroup (E y)] [∀ y, ContinuousSMul ℝ (E y)]
  {s : ∀ y, E y}

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

/-- Transport a section in the direction opposite to a homotopy from the identity. -/
theorem transport_zeros (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))
    {g : C(M,M)} (h : (ContinuousMap.id M).Homotopic g) :
    ∃ t : ∀ y, E y, (Continuous fun x ↦ TotalSpace.mk' F x (t x)) ∧
      ∀ x, t x = 0 ↔ s (g x) = 0 := by
  obtain ⟨e, -, he⟩ := h.exists_continuousLinearEquiv_pullback (𝕜 := ℝ) (F := F) (E := E)
  let u : M → TotalSpace F ((g : M → M) *ᵖ E) :=
    fun x ↦ TotalSpace.mk' F (E := (g : M → M) *ᵖ E) x (s (g x))
  have hu : Continuous u :=
    Pullback.continuous_iff.2 ⟨continuous_id, hs.comp g.continuous⟩
  refine ⟨fun x ↦ (e x).symm (s (g x)), ?_, fun x ↦ ?_⟩
  · exact (Pullback.continuous_lift F E (ContinuousMap.id M : M → M)).comp (he.comp hu)
  · exact (e x).symm.map_eq_zero_iff

/-- Localize the zero set inside any prescribed infinite set. Smoothness of
the transported section and a smooth lift of the isotopy are unnecessary. -/
theorem localize_zeros {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [ChartedSpace V M] [PreconnectedSpace M]
    (hdim : 1 < Module.rank ℝ V)
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))
    (hz : {x | s x = 0}.Finite) {U : Set M} (hU : U.Infinite) :
    ∃ t : ∀ y, E y, (Continuous fun x ↦ TotalSpace.mk' F x (t x)) ∧ {x | t x = 0}.Finite ∧ {x | t x = 0} ⊆ U := by
  classical
  let Z := {x | s x = 0}
  let : Fintype Z := hz.fintype
  let : Infinite U := hU.to_subtype
  let a : Z ↪ U := ((Fintype.equivFin Z).toEmbedding.trans Fin.valEmbedding).trans
    (Infinite.natEmbedding U)
  obtain ⟨Φ, _, _, _, hΦ, _⟩ := AmbientIsotopy.exists_final_comp_eq_of_isPreconnected
    (M := M) hdim isOpen_univ isPreconnected_univ
    (f := fun z : Z ↦ (a z).val) (g := fun z : Z ↦ z.val)
    (Subtype.val_injective.comp a.injective) Subtype.val_injective
    (fun _ ↦ mem_univ _) (fun _ ↦ mem_univ _)
  obtain ⟨t, ht, hz'⟩ := transport_zeros hs (g := Φ.final) ⟨Φ.toHomotopy⟩
  refine ⟨t,ht,?_,fun x hx ↦ ?_⟩
  · exact (hz.preimage Φ.finalHomeomorph.injective.injOn).subset (fun x hx ↦ by
      rw [mem_preimage, Φ.finalHomeomorph_apply]; exact (hz' x).mp hx)
  let z : Z := ⟨Φ.final x,(hz' x).mp hx⟩
  have he : (a z).val = x := by
    apply Φ.finalHomeomorph.injective
    rw [Φ.finalHomeomorph_apply, Φ.finalHomeomorph_apply]
    exact congrFun hΦ z
  exact he ▸ (a z).property

end ComplexGeometry.SurfaceAnalysis
