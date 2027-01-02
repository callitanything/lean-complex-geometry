module

import ComplexGeometry.Fibration.RegularFiber.Basic
import ComplexGeometry.Manifold.Topology.CompactHomology
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Finite generation of integral homology of compact regular fibers
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E D : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)

include hp in
theorem moduleFinite_integralHomology_regularFiber
    (b : B) (hn : ∃ x, p x = b)
    (hy : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))
    [CompactSpace ↥(p ⁻¹' {b})] (n : ℕ) :
    Module.Finite ℤ (IntegralHomology ↥(p ⁻¹' {b}) n) := by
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
  let : IsManifold 𝓘(ℂ, F) ∞ ↥(p ⁻¹' {b}) := A.isManifold
  exact moduleFinite_integralHomology_compact F ↥(p ⁻¹' {b}) n

end ComplexGeometry
