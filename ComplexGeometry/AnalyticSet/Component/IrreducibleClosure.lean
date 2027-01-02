module

import ComplexGeometry.AnalyticSet.Regular.RegularAlternative
import ComplexGeometry.AnalyticSet.Component.RegularComponentCover
public import ComplexGeometry.AnalyticSet.AnalyticComponents
import ComplexGeometry.Topology.Connectedness.LocalAlternative
public import ComplexGeometry.AnalyticSet.Component.RegularComponents
import ComplexGeometry.AnalyticSet.Component.RegularComponent
import ComplexGeometry.AnalyticSet.Equation.ReducedSimpleEquation

/-!
# Analytic irreducibility of the closure of a regular component
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {x c : M} {Z : Set M} {f g : M → ℂ} {T A : Set M}

theorem eventually_mem_regularComponent_iff (ht : T ∈ regularComponents E Z) (hx : x ∈ T) :
    ∀ᶠ y in 𝓝 x, y ∈ Z ↔ y ∈ T := by
  obtain ⟨a, ha, rfl⟩ := ht
  have hxR : x ∈ hypersurfaceRegularLocus E Z := connectedComponentIn_subset _ _ hx
  have hcomp : connectedComponentIn (hypersurfaceRegularLocus E Z) a =
      connectedComponentIn (hypersurfaceRegularLocus E Z) x := connectedComponentIn_eq hx
  filter_upwards [eventually_mem_hypersurfaceRegularLocus hxR,
    eventually_mem_regular_component hxR] with y hyreg hycomp
  constructor
  · intro hyZ
    have hyR := hyreg hyZ
    rw [hcomp, ← hycomp hyR]
    exact mem_connectedComponentIn hyR
  · intro hyT
    exact (connectedComponentIn_subset _ _ hyT).1

theorem IsAnalyticSubset.subset_or_closure_diff (ha : IsAnalyticSubset E A)
    (ht : T ∈ regularComponents E Z) :
    T ⊆ A ∨ closure (T \ A) = closure T := by
  apply subset_or_closure_diff_of_local_alternative (connected_of_mem_regularComponents ht).isPreconnected
    (S := Z) ?_ ?_ ?_
  · intro y hy
    obtain ⟨a, ha, rfl⟩ := ht
    exact (connectedComponentIn_subset _ _ hy).1
  · intro y hy
    exact (eventually_mem_regularComponent_iff ht hy).mono (fun _ h ↦ h.mp)
  · intro y hy
    have hyR : y ∈ hypersurfaceRegularLocus E Z := by
      obtain ⟨a, ha, rfl⟩ := ht
      exact connectedComponentIn_subset _ _ hy
    exact ha.regular_alternative hyR

theorem IsAnalyticHypersurface.irreducible_closure (h : IsAnalyticHypersurface E Z)
    (ht : T ∈ regularComponents E Z) :
    IsIrreducibleAnalyticSubset E (closure T) := by
  refine ⟨(h.closure_regularComponent ht).isAnalyticSubset,
    (connected_of_mem_regularComponents ht).nonempty.mono subset_closure, ?_⟩
  intro A B ha hb hcover
  rcases ha.subset_or_closure_diff ht with hTA | hTA
  · left
    exact closure_minimal hTA ha.isClosed
  · right
    have hTB : T \ A ⊆ B := by
      intro y hy
      exact (hcover (subset_closure hy.1)).resolve_left hy.2
    have hh := closure_mono hTB
    rw [hTA, hb.isClosed.closure_eq] at hh
    exact hh

end ComplexGeometry
