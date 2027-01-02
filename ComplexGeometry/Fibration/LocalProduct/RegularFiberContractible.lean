module

import ComplexGeometry.Fibration.RegularFiber.Basic
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# Local contractibility of regular fibers without choosing a model
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

theorem locallyContractible_regularFiber
    {D E M B : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]
    {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
    (b : B) (hn : ∃ x, p x = b)
    (hy : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) :
    LocallyContractibleSpace ↥(p ⁻¹' {b}) := by
  obtain ⟨x, hx⟩ := hn
  let f : E →ₗ[ℂ] D := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x).toLinearMap
  let F := LinearMap.ker f
  have hf : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr (hy x hx)
  have hdim : Module.finrank ℂ E = Module.finrank ℂ (F × D) := by
    have hr := LinearMap.finrank_range_add_finrank_ker f
    rw [hf, finrank_top] at hr
    rw [Module.finrank_prod]
    exact hr.symm.trans (Nat.add_comm _ _)
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hdim
  let A := regularFiberAtlas e hp b hy
  let : ChartedSpace F ↥(p ⁻¹' {b}) := A.chartedSpace
  exact locallyContractible_of_real_model F ↥(p ⁻¹' {b})

end ComplexGeometry
