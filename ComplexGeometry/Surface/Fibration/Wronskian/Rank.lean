module

import ComplexGeometry.Surface.Fibration.Wronskian.FiberKernel
public import ComplexGeometry.Surface.Fibration.Wronskian.Section

/-!
# The rank of the Wronskian when restriction to one fiber is injective
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (e : Basis (Fin 2) ℂ E) (s t : L.sections)
variable {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] {i : Y → X} {b : B}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  (hc : ∀ y, p (i y) = b)
  (hr : ∀ y, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p (i y)))
variable [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) ∞ Y] [PreconnectedSpace Y]
  (hj : Injective (L.pullbackSections hi))

include hc hr hj

theorem ker_relativeWronskian_eq_span (hs : s ≠ 0) :
    LinearMap.ker (relativeWronskian hp e s) = Submodule.span ℂ {s} := by
  have hn : L.pullbackSections hi s ≠ 0 := (map_ne_zero_iff _ hj).mpr hs
  obtain ⟨y,hy⟩ : ∃ y, s.val (i y) ≠ 0 := by
    by_contra! hz
    exact hn (Subtype.ext (funext hz))
  refine le_antisymm (fun t ht ↦ Submodule.mem_span_singleton.mpr ?_)
    (Submodule.span_le.mpr (singleton_subset_iff.mpr (LinearMap.mem_ker.mpr
      (relativeWronskian_self hp e s))))
  refine ⟨t.val (i y) / s.val (i y),hj ?_⟩
  rw [map_smul]
  exact (eq_smul_on_fiber_of_relativeWronskian_eq_zero hp e s t hi hc hr
    (LinearMap.mem_ker.mp ht) hy).symm

variable (L) in
include e in
theorem finrank_le_wronskianLine_add_one [FiniteDimensional ℂ L.sections]
    [FiniteDimensional ℂ (L.wronskianLine hp).sections] :
    finrank ℂ L.sections ≤ finrank ℂ (L.wronskianLine hp).sections + 1 := by
  cases subsingleton_or_nontrivial L.sections with
  | inl h => rw [finrank_zero_of_subsingleton]; exact Nat.zero_le _
  | inr h =>
    obtain ⟨v,hv⟩ := exists_ne (0 : L.sections)
    have hw := (relativeWronskian hp e v).finrank_range_add_finrank_ker
    rw [ker_relativeWronskian_eq_span hp e v hi hc hr hj hv,finrank_span_singleton hv] at hw
    rw [← hw]
    exact Nat.add_le_add_right (Submodule.finrank_le _) 1

end ComplexGeometry.LineCocycle
