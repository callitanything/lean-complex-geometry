module

import ComplexGeometry.Topology.FiberBundle.LocalProduct.TubeHomeomorph
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import ComplexGeometry.Fibration.RegularFiber.Basic

/-!
# Path connectedness on a regular fiber of the restricted map
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E D : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p) {U : Opens B} (a : U)
  (hn : ∃ x, p x = a.val)
  (ha : ∀ x, p x = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

include hn ha in
theorem pathConnectedSpace_restrictedFiber (hc : IsPreconnected (p ⁻¹' {a.val})) :
    PathConnectedSpace ↥(tubeProjection hp.continuous U ⁻¹' {a}) := by
  obtain ⟨x, hx⟩ := hn
  let f : E →ₗ[ℂ] D := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x).toLinearMap
  let F := LinearMap.ker f
  have hf : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr (ha x hx)
  have hdim : Module.finrank ℂ E = Module.finrank ℂ (F × D) := by
    have hr := LinearMap.finrank_range_add_finrank_ker f
    rw [hf, finrank_top] at hr
    rw [Module.finrank_prod]
    exact hr.symm.trans (Nat.add_comm _ _)
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hdim
  let A := regularFiberAtlas e hp a.val ha
  let : ChartedSpace F ↥(p ⁻¹' {a.val}) := A.chartedSpace
  let : LocallyPathConnectedSpace ↥(p ⁻¹' {a.val}) := ChartedSpace.locallyPathConnectedSpace F _
  let : ConnectedSpace ↥(p ⁻¹' {a.val}) :=
    isConnected_iff_connectedSpace.mp ⟨⟨x, hx⟩, hc⟩
  let : PathConnectedSpace ↥(p ⁻¹' {a.val}) := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  exact (tubeFiberHomeomorph hp.continuous a).pathConnectedSpace

end ComplexGeometry
