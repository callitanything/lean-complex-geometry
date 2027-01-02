module

import ComplexGeometry.AnalyticSet.Complement.AnalyticHomology
import ComplexGeometry.Topology.Covering.Components.ProjectedLoops
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import ComplexGeometry.AnalyticSet.Complement.AnalyticComplement
public import ComplexGeometry.Topology.Homology.Singular.SingularMap
import ComplexGeometry.Manifold.Topology.SimplyConnectedOpen
import ComplexGeometry.Topology.Homology.DegreeOne.HomologySurjection

/-!
# Surjectivity on first homology from an open part of the base

No condition on the omitted fibers is needed. Even the surjectivity of
the map is used only away from the analytic set.
-/

public section

open Function Set TopologicalSpace

namespace ComplexGeometry

universe u

theorem surjective_firstHomology_map_of_open_tube
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {X B : Type u} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    [TopologicalSpace B] [ChartedSpace E B] [PreconnectedSpace B] {π : X → B}
    (hp : Continuous π) {V : Opens B} (ha : IsAnalyticComplement E F V)
    (hn : (V : Set B).Nonempty) (ho : IsOpenMap (tubeProjection hp V))
    (hs : Surjective (tubeProjection hp V))
    (hc : ∀ b : V, IsPreconnected (tubeProjection hp V ⁻¹' {b})) :
    Surjective (FirstHomology.map (⟨π,hp⟩ : C(X,B))) := by
  let := (fiberTube hp V).isOpen.locallyPathConnectedSpace
  let := ha.pathConnected hn
  let q : C(fiberTube hp V,V) := ⟨tubeProjection hp V,continuous_tubeProjection hp V⟩
  let j : C(fiberTube hp V,X) := ⟨Subtype.val,continuous_subtypeVal⟩
  let k : C(V,B) := ⟨Subtype.val,continuous_subtypeVal⟩
  obtain ⟨x,_⟩ := hs hn.to_subtype.some
  have hq : Surjective (FirstHomology.map q) := by
    apply surjective_firstHomology_map_of_fundamentalGroup (x := x)
    exact surjective_fundamentalGroup_map_of_dense_fibers q.continuous ho hs
      (dense_univ.mono fun b _ ↦ hc b) (exists_simplyConnected_open_of_real_model E) x
  intro a
  obtain ⟨b,hb⟩ := ha.surjective_firstHomology_map hn a
  obtain ⟨c,hc⟩ := hq b
  refine ⟨FirstHomology.map j c,?_⟩
  rw [← FirstHomology.map_comp]
  change FirstHomology.map (k.comp q) c = a
  rw [FirstHomology.map_comp,hc]
  exact hb

end ComplexGeometry
