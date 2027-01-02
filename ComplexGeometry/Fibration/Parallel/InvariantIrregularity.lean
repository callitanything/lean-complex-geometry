module

import ComplexGeometry.Fibration.Parallel.Irregularity
import ComplexGeometry.Fibration.Parallel.RegularRationalSections
import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelEvaluation
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelFiberClasses
import ComplexGeometry.Fibration.LocalProduct.RegularProducts

/-!
# Detecting excess irregularity by an invariant rational class
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p)
  [T2Space X] [CompactSpace B] [ConnectedSpace B]
  (hc : ∀ b, IsPreconnected (p ⁻¹' {b}))
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))

include hs hc hd in
omit [ConnectedSpace B] in
theorem curveGenus_lt_irregularity_of_parallel
    (c : parallelFiberClasses (⟨p,hp.continuous⟩ : C(X,B)) ⊤ 1) (hn : c ≠ 0) :
    curveGenus B < finrank ℂ (holomorphicCohomology E X 1) := by
  let := FiniteDimensional.proper ℂ E
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  let := ChartedSpace.secondCountable_of_sigmaCompact ℂ B
  obtain ⟨s,rfl⟩ := (bijective_rationalValues hp hp.continuous.isProperMap hs
    (U := ⊤) (fun x _ ↦ hd x)).surjective c
  have hs' : s ≠ 0 := fun h ↦ hn (by rw [h,map_zero])
  exact curveGenus_lt_irregularity_of_coefficient_section hp hs hc
    (Rat.castHom ℂ).toAddMonoidHom Rat.cast_injective (by simp) s hs'

include hs hc hd in
/-- The invariant class is only required on one fiber. -/
theorem curveGenus_lt_irregularity_of_invariant (a : ↥(⊤ : Opens B))
    (α : RationalCohomology ↥(p ⁻¹' {a.val}) 1)
    (hf : α ∈ invariantFiberClasses (⟨p,hp.continuous⟩ : C(X,B)) a 1) (hn : α ≠ 0) :
    curveGenus B < finrank ℂ (holomorphicCohomology E X 1) := by
  let := ChartedSpace.secondCountable_of_sigmaCompact ℂ B
  let := ChartedSpace.locallyPathConnectedSpace ℂ B
  let : PathConnectedSpace B := PathConnectedSpace.of_locallyPathConnectedSpace
  let : PathConnectedSpace ↥(⊤ : Opens B) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_univ (X := B))
  have ht := hasLocalProducts_tube hp hp.continuous.isProperMap hs
    (U := ⊤) (fun x _ ↦ hd x)
  obtain ⟨c,he,_⟩ := ht.existsUnique_parallel (fun b ↦
    hp.continuous.isProperMap.isCompact_preimage isCompact_singleton) hf
  apply curveGenus_lt_irregularity_of_parallel hp hs hc hd c
  exact fun h ↦ hn (he.symm.trans (by rw [h,map_zero]))

end ComplexGeometry
