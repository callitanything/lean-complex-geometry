module

public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree

/-!
# The degree of a section in a bundle chart
-/

@[expose] public noncomputable section

open Set Bundle CategoryTheory Topology TauCeti
namespace ComplexGeometry.SurfaceAnalysis

variable {M V F : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace V M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : M → Type} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
  [∀ y, TopologicalSpace (E y)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ} (o : VectorBundleOrientation F E (Fin (n+1)))
  (hF : Module.finrank ℝ F = n+1) (hV : Module.finrank ℝ V = n+1)
  (oM : HomologicalOrientation M V (n+1))
  {s : ∀ y, E y} (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))
  (e : Trivialization F (π F E)) [e.IsLinear ℝ]

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

/-- All zeros lie in a single chart on which the two fiber orientations agree.
This formula needs only continuity and a finite zero set. -/
theorem chart_degree
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) ⊆ e.baseSet)
    (hZ : {x | s x = 0}.Finite) (hZU : {x | s x = 0} ⊆ U)
    (ω : Orientation ℝ F (Fin (n+1)))
    (ho : ∀ x ∈ U, ∀ hx : x ∈ e.baseSet, e.mapOrientation _ hx (o x) = ω)
    (oF : HomologicalOrientation F F (n+1)) (hoF : oF 0 = ω.localOrientation hF) :
    (oM.comap U.isOpenEmbedding').localDegree oF hV (fiberCoord hs e hU) 0 =
      (oM.evalFundamentalClass hV (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.id M) (o.eulerClass hF)).down := by
  classical
  have hZ' : ((fiberCoord hs e hU) ⁻¹' ({0} : Set F)).Finite :=
    (hZ.preimage (Subtype.val_injective (p := (· ∈ U))).injOn).subset fun x hx ↦
      (fiberCoord_eq_zero_iff hs e hU x).mp hx
  rw [(oM.comap U.isOpenEmbedding').localDegree_eq_sum_localIndex oF hV hF (fiberCoord hs e hU) hZ',
    o.evalFundamentalClass_eulerClass_eq_sum_sectionIndex hF oM hs hV hZ]
  refine Finset.sum_bij (fun x _ ↦ x.val) ?_ ?_ ?_ ?_
  · intro x hx
    exact hZ.mem_toFinset.mpr ((fiberCoord_eq_zero_iff hs e hU x).mp
      (hZ'.mem_toFinset.mp hx))
  · exact fun _ _ _ _ h ↦ Subtype.ext h
  · intro z hz
    have hz0 := hZ.mem_toFinset.mp hz
    let t : U := ⟨z,hZU hz0⟩
    exact ⟨t,hZ'.mem_toFinset.mpr ((fiberCoord_eq_zero_iff hs e hU t).mpr hz0),rfl⟩
  · intro x hx
    have hx0 := (fiberCoord_eq_zero_iff hs e hU x).mp (hZ'.mem_toFinset.mp hx)
    exact (o.sectionIndex_eq_localIndex_fiberCoord hF oM hs e U x.property hx0 hU
      ((U.isOpen.eventually_mem x.property).mono fun z hz ↦ ho z hz) oF hoF).symm

end ComplexGeometry.SurfaceAnalysis
