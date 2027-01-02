module

import ComplexGeometry.Fibration.Connected.FiberTrace
import ComplexGeometry.AnalyticSet.Complement.AnalyticHomology
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.Homotopy.Path
import ComplexGeometry.Topology.Connectedness.TraceConnected
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Paths in a curve after deleting further points
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {U V : Opens B}

/-- A path in the larger open set can be moved off the extra punctures while
keeping its endpoints in the smaller open set fixed. -/
theorem exists_path_in_open_of_discrete_compl [PreconnectedSpace U] (hv : V ≤ U)
    (hd : IsDiscrete (V : Set B)ᶜ) (a b : V)
    (γ : Path (Set.inclusion hv a) (Set.inclusion hv b)) :
    ∃ δ : Path a b, γ.Homotopic (δ.map (continuous_inclusion hv)) := by
  let W : Opens U := fiberTube (continuous_subtypeVal : Continuous (Subtype.val : U → B)) V
  let ha : W := ⟨⟨a.val, hv a.property⟩, a.property⟩
  let hb : W := ⟨⟨b.val, hv b.property⟩, b.property⟩
  have hW : IsAnalyticComplement ℂ ℂ W :=
    isAnalyticComplement_fiberTube (E := ℂ) contMDiff_subtypeVal hd
  obtain ⟨δ, hδ⟩ := hW.exists_path (x := ha) (y := hb) γ
  let j : C(W, V) := ⟨fun x ↦ ⟨x.val.val, x.property⟩,
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  let η : Path a b := δ.map j.continuous
  refine ⟨η, ?_⟩
  have he : η.map (continuous_inclusion hv) = δ.map continuous_subtypeVal := by
    ext t
    rfl
  rw [he]
  exact hδ.symm

theorem pathConnectedSpace_open_of_discrete_compl [PreconnectedSpace B]
    (hd : IsDiscrete (U : Set B)ᶜ) (hn : (U : Set B).Nonempty) :
    PathConnectedSpace U := by
  have : ConnectedSpace B := ⟨hn.to_subtype.map Subtype.val⟩
  have hU := isAnalyticComplement_fiberTube (E := ℂ) (f := id) contMDiff_id hd
  exact (hU.connectedTrace hn).pathConnected

end ComplexGeometry
