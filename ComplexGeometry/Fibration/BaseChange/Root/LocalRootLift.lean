module

import ComplexGeometry.Fibration.BaseChange.Root.RootBranches
import ComplexGeometry.Manifold.Germ.FiniteAnalyticChoice
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameter

/-!
# Choosing one holomorphic sheet of a power base change locally
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)
  [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} {N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N]
  {g : N → M} {z : N → ℂ} (hg : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ g)
  (hz : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ) ∞ z)
  (he : ∀ y, z y ^ D.multiplicity = f (g y))

include hg hz he

theorem exists_localLift (x : N) :
    ∃ v : N → D.Cover, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ v y ∧
      D.projection (v y) = g y ∧ D.parameter (v y) = z y := by
  obtain ⟨U, σ, hU, hxU, hσ, hbranches⟩ := D.exists_branches (g x)
  have hnear : ∀ᶠ y in 𝓝 x, g y ∈ U :=
    hg.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)
  have hgi (i : Fin D.multiplicity) :
      ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ (D.parameter ∘ σ i ∘ g) x := by
    exact (D.contMDiff_parameter (σ i (g x))).comp x
      (((hσ i ⟨g x, hxU⟩).contMDiffAt).comp x (hg x))
  have hchoice : ∀ᶠ y in 𝓝 x, ∃ i, z y = (D.parameter ∘ σ i ∘ g) y := by
    filter_upwards [hnear] with y hy
    exact ((hbranches (g y) hy).2.1 (z y)).mp (he y)
  obtain ⟨i, hi⟩ := exists_eventuallyEq_of_finite_holomorphic (hz x) hgi hchoice
  refine ⟨σ i ∘ g, ?_⟩
  filter_upwards [hnear, hi] with y hy hyi
  refine ⟨((hσ i ⟨g y, hy⟩).contMDiffAt).comp y (hg y), ?_, ?_⟩
  · exact (hbranches (g y) hy).1 i
  · exact hyi.symm

end RootPresentation

end ComplexGeometry
