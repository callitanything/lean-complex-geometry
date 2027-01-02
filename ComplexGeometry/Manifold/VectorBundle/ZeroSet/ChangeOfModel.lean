module

import ComplexGeometry.Manifold.VectorBundle.ZeroSet.ChartDegree
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass

/-!
# Changing the vector spaces used to compute a local degree
-/

@[expose] public noncomputable section

open Set Bundle CategoryTheory Topology TauCeti
namespace ComplexGeometry.SurfaceAnalysis

variable {M W V F : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [ChartedSpace V M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {E : M → Type} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
  [∀ y, TopologicalSpace (E y)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 190000

/-- The degree remains zero after independent changes of the base
and fiber coordinates. No orientation convention for either change is needed. -/
theorem change_model_degree {n : ℕ} (o : VectorBundleOrientation F E (Fin (n+1)))
    (hF : Module.finrank ℝ F = n+1)
    (hV : Module.finrank ℝ V = n+1)
    (hW : Module.finrank ℝ W = n+1)
    (oM : HomologicalOrientation M V (n+1))
    (hEuler : (oM.evalFundamentalClass hV (ModuleCat.of ℤ (ULift.{0} ℤ))
      (ContinuousMap.id M) (o.eulerClass hF)).down = 0)
    {s : ∀ y, E y} (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))
    (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) ⊆ e.baseSet)
    (hZ : {x | s x = 0}.Finite) (hZU : {x | s x = 0} ⊆ U)
    (ω : Orientation ℝ F (Fin (n+1)))
    (ho : ∀ x ∈ U, ∀ hx : x ∈ e.baseSet, e.mapOrientation _ hx (o x) = ω)
    (j : W ≃ₜ U) (k : F ≃L[ℝ] W) :
    ∃ a : HomologicalOrientation W W (n+1), a.localDegree a hW
      (k.toHomeomorph.toContinuousMap.comp ((fiberCoord hs e hU).comp j.toContinuousMap)) 0 = 0 := by
  obtain ⟨w⟩ := LocalOrientation.nonempty hW (0 : W)
  let a : HomologicalOrientation W W (n+1) := HomologicalOrientation.ofSimplyConnectedSpace 0 w
  let b := oM.comap U.isOpenEmbedding'
  let c : HomologicalOrientation F F (n+1) :=
    HomologicalOrientation.ofSimplyConnectedSpace 0 (ω.localOrientation hF)
  have hc : c 0 = ω.localOrientation hF := by simp [c]
  have hz := (chart_degree o hF hV oM hs e U hU hZ hZU ω ho c hc).trans hEuler
  have hund : PreconnectedSpace U := by
    rw [preconnectedSpace_iff_univ, ← j.surjective.range_eq]
    exact isPreconnected_range j.continuous
  let f := fiberCoord hs e hU
  have hf : IsCompact (f ⁻¹' ({0} : Set F)) :=
    ((hZ.preimage (Subtype.val_injective (p := (· ∈ U))).injOn).subset
      (fun x hx ↦ (fiberCoord_eq_zero_iff hs e hU x).mp hx)).isCompact
  have hj : IsProperMap j.toContinuousMap := j.isProperMap
  have h1 : a.localDegree c hW (f.comp j.toContinuousMap) 0 = 0 := by
    rw [a.localDegree_comp b c hW hV hF hf hj]
    exact mul_eq_zero_of_right _ hz
  let i := k.toHomeomorph.toContinuousMap
  have h0 : i 0 = 0 := map_zero k
  have hi : i ⁻¹' {i 0} = {0} := by
    ext z
    exact k.injective.eq_iff
  refine ⟨a,?_⟩
  have hh := a.localDegree_comp_of_preimage_eq_singleton c a hW hF hW
    (f.comp j.toContinuousMap) hi
  rw [h0,h1,mul_zero] at hh
  exact hh

end ComplexGeometry.SurfaceAnalysis
