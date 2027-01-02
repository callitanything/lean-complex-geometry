module

import ComplexGeometry.AnalyticSet.Meridian.Local.ProjectedMeridian
import ComplexGeometry.Fibration.Connected.FiberTrace
import ComplexGeometry.AnalyticSet.Meridian.Kernel.RationalMeridians
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube

/-!
# The kernel of filling a fiber projects nontrivially on first homology
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [PreconnectedSpace M]
  [ParacompactSpace B] [ContractibleSpace B]
  {V : Opens B} (hv : ∀ y, y ∈ V ↔ y ≠ b)
  (hs : Surjective p) (a : V)

include hv hs a in
theorem surjective_and_exists_projection_ne_zero :
    Surjective (RationalHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(fiberTube hp.continuous V, M)) 1) ∧
      ∃ z : RationalHomology (fiberTube hp.continuous V) 1,
        RationalHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(fiberTube hp.continuous V, M)) 1 z = 0 ∧
          RationalHomology.map ((⟨p, hp.continuous⟩ : C(M, B)).restrictPreimage V) 1 z ≠ 0 := by
  have hd : IsDiscrete (V : Set B)ᶜ := by
    have heq : (V : Set B)ᶜ = {b} := by
      ext y
      simp [hv y]
    rw [heq]
    exact (Set.finite_singleton b).isDiscrete
  have h : IsAnalyticComplement E ℂ (fiberTube hp.continuous V) :=
    isAnalyticComplement_fiberTube hp hd
  obtain ⟨x, hx⟩ := hs a
  have hn : (fiberTube hp.continuous V : Set M).Nonempty := by
    exact ⟨x, by change p x ∈ V; rw [hx]; exact a.property⟩
  refine ⟨h.surjective_rationalHomology_map_one hn, ?_⟩
  obtain ⟨z, hz, hne⟩ := exists_fillingMeridian_ne_zero hp b hv hs a
  refine ⟨IntegralHomology.toRational (fiberTube hp.continuous V) 1 z, ?_, hne⟩
  apply LinearMap.mem_ker.mp
  rw [h.ker_rationalHomology_map_eq_span_fillingMeridians hn]
  exact Submodule.subset_span ⟨z, hz, rfl⟩

end ComplexGeometry
