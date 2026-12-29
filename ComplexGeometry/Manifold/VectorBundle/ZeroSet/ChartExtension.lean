module

public import ComplexGeometry.Manifold.VectorBundle.ZeroSet.ChartDegree

/-!
# Extending a replacement section from a coordinate chart
-/

@[expose] public noncomputable section

open Set Bundle Metric Topology TauCeti
namespace ComplexGeometry.SurfaceAnalysis

variable {M V W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : M → Type} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
  [∀ y, TopologicalSpace (E y)] [TopologicalSpace (TotalSpace V E)]
  [FiberBundle V E] [VectorBundle ℝ V E]
  {s : ∀ y, E y} (hs : Continuous fun x ↦ TotalSpace.mk' V x (s x))
  (e : Trivialization V (π V E)) [e.IsLinear ℝ]
  (U : TopologicalSpace.Opens M) (hU : (U : Set M) ⊆ e.baseSet)
  (j : W ≃ₜ U)
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 170000

omit [FiniteDimensional ℝ V] [(y : M) → TopologicalSpace (E y)] [FiberBundle V E] [VectorBundle ℝ V E] in
/-- Put a replacement in a bundle chart. Agreement outside the open unit
ball also guarantees continuity at the edge of the trivializing open set. -/
theorem repair_in_chart (g : C(W,V)) (hg : ∀ z, g z ≠ 0)
    (hrep : ∀ z, 1 ≤ ‖z‖ → g z = fiberCoord hs e hU (j z))
    (hZ : {x | s x = 0} ⊆ U) :
    ∃ t : ∀ y, E y, (Continuous fun x ↦ TotalSpace.mk' V x (t x)) ∧ ∀ x, t x ≠ 0 := by
  classical
  let t : ∀ y, E y := fun x ↦ if hx : x ∈ U then
    e.symm x (g (j.symm ⟨x,hx⟩)) else s x
  have ht (x : U) : t x.val = e.symm x.val (g (j.symm x)) := dite_eq_left x.property
  refine ⟨t,continuous_iff_continuousAt.mpr fun x ↦ ?_,fun x ↦ ?_⟩
  · by_cases hx : x ∈ U
    · have hc : ContinuousOn (fun y ↦ TotalSpace.mk' V y (t y)) (U : Set M) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hh : Continuous fun y : U ↦ (y.val,g (j.symm y)) :=
          continuous_subtypeVal.prodMk (g.continuous.comp j.symm.continuous)
        exact (e.continuousOn_symm.comp_continuous hh
          (fun y ↦ ⟨hU y.property,mem_univ _⟩)).congr fun y ↦ by
            change TotalSpace.mk y.val (e.symm y.val (g (j.symm y))) = TotalSpace.mk y.val (t y.val)
            rw [ht]
      exact hc.continuousAt (U.isOpen.mem_nhds hx)
    · let K := (fun v ↦ (j v).val) '' closedBall (0 : W) 1
      have hK : IsClosed K := ((isCompact_closedBall _ _).image
        (continuous_subtypeVal.comp j.continuous)).isClosed
      have hxK : x ∈ Kᶜ := by
        rintro ⟨y,_,rfl⟩
        exact hx (j y).property
      apply hs.continuousAt.congr
      filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
      change TotalSpace.mk y (s y) = TotalSpace.mk y (t y)
      by_cases hyU : y ∈ U
      · let z := j.symm ⟨y,hyU⟩
        have hj : j z = ⟨y,hyU⟩ := j.apply_symm_apply _
        have hn : 1 ≤ ‖z‖ := le_of_not_gt fun h ↦ hy ⟨z,
          mem_closedBall_zero_iff.mpr h.le, congrArg Subtype.val hj⟩
        have he := hrep z hn
        rw [hj] at he
        have ht' : t y = s y := by
          rw [ht ⟨y,hyU⟩,he,fiberCoord_apply]
          exact e.symm_apply_apply_mk (hU hyU) _
        rw [ht']
      · simp [t,hyU]
  · by_cases hx : x ∈ U
    · rw [ht ⟨x,hx⟩]
      exact fun h ↦ hg _ ((e.linearEquivAt ℝ x (hU hx)).symm.map_eq_zero_iff.mp h)
    · simp only [t, dite_eq_right hx]
      exact fun h ↦ hx (hZ h)

end ComplexGeometry.SurfaceAnalysis
