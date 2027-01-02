module

import ComplexGeometry.Surface.Resolution.Multiplicity.SurfaceContact
import ComplexGeometry.LineBundle.Section.FiniteMultiplicity
public import ComplexGeometry.Divisor.Multiplicity.SmoothSupportAt
public import ComplexGeometry.LineBundle.Section.Differential.Multiplicity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify

/-!
# Finiteness of the singular points of maximal multiplicity
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [T2Space X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {L : LineCocycle E X ι} {s : L.sections} {x : X} {m k : ℕ}

/-- Points where the support is not smooth and the defining section
has order at least `n`. The order includes all multiplicities. -/
def singularLocusGE (s : L.sections) (n : ℕ) : Set X :=
  {x | ¬ HasSmoothSupportAt s x ∧ (n : ℕ∞) ≤ L.multiplicityAt s x}

omit [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] in
theorem pos_of_not_hasSmoothSupportAt (h : ¬ HasSmoothSupportAt s x) :
    0 < L.multiplicityAt s x := by
  rw [multiplicityAt_pos]
  exact of_not_not fun hn ↦ h fun hz ↦ (hn hz).elim

variable (e : E ≃L[ℂ] ℂ × ℂ)

include e

theorem isOpen_multiplicityAt_le (s : L.sections) (n : ℕ∞) :
    IsOpen {y | L.multiplicityAt s y ≤ n} :=
  isOpen_iff_mem_nhds.mpr fun y hy ↦
    (eventually_multiplicityAt_le e s y).mono fun _ h ↦ h.trans hy

theorem isClosed_singularLocusGE (s : L.sections) (n : ℕ) :
    IsClosed (singularLocusGE s n) := by
  have ho : IsOpen {x | L.multiplicityAt s x < n} :=
    isOpen_iff_mem_nhds.mpr fun x hx ↦
      (eventually_multiplicityAt_le e s x).mono fun _ h ↦ h.trans_lt hx
  simpa [singularLocusGE,Set.compl_ofPred,Set.ofPred_and] using
    (isOpen_hasSmoothSupportAt s).isClosed_compl.inter ho.isClosed_compl

theorem exists_multiplicity_bound_on {K : Set X} (hK : IsCompact K)
    (hd : ∀ x ∈ K, L.multiplicityAt s x ≠ ⊤) :
    ∃ n : ℕ, ∀ x ∈ K, L.multiplicityAt s x ≤ n := by
  let U : ℕ → Set X := fun n ↦ {y | L.multiplicityAt s y ≤ n}
  have hc : K ⊆ ⋃ n, U n := by
    intro y hy
    obtain ⟨n,hn⟩ := ENat.exists_nat_gt (hd y hy)
    exact mem_iUnion.mpr ⟨n,hn.le⟩
  have hm : Monotone U := fun i j hij y hx ↦
    (show L.multiplicityAt s y ≤ i from hx).trans (Nat.cast_le.mpr hij)
  obtain ⟨n,hn⟩ := hK.elim_directed_cover U
    (fun i ↦ isOpen_multiplicityAt_le e s i) hc hm.directed_le
  exact ⟨n,fun _ hx ↦ hn hx⟩

theorem exists_multiplicity_bound [CompactSpace X] (hd : Dense {x | s.val x ≠ 0}) :
    ∃ n : ℕ, ∀ x, L.multiplicityAt s x ≤ n := by
  simpa using exists_multiplicity_bound_on (s := s) e isCompact_univ
    (fun y _ ↦ multiplicityAt_ne_top_of_dense hd y)

/-- The bound is needed only on the singular locus of the support.
The multiplicity on a smooth multiple component can be larger. -/
theorem finite_inter_singularLocusGE {K : Set X} (hK : IsCompact K)
    (hb : ∀ y ∈ K, ¬ HasSmoothSupportAt s y → L.multiplicityAt s y ≤ m) :
    (K ∩ singularLocusGE s m).Finite := by
  let S := singularLocusGE s m
  have hc : Sᶜ ∈ codiscreteWithin K := by
    rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
    intro y hyK
    apply mem_of_superset _ (subset_union_left (s := Sᶜ) (t := Kᶜ))
    by_cases hy : y ∈ S
    · have hm : L.multiplicityAt s y = m := le_antisymm (hb y hyK hy.1) hy.2
      cases m with
      | zero =>
        have hp := pos_of_not_hasSmoothSupportAt hy.1
        simp [hm] at hp
      | succ m =>
        obtain ⟨k,hk⟩ := exists_contactOrderAt e hy.1 hm
        filter_upwards [hk.eventually_lt] with z hz
        exact fun h ↦ hz.not_ge h.2
    · exact mem_nhdsWithin_of_mem_nhds
        ((isClosed_singularLocusGE e s m).isOpen_compl.mem_nhds hy)
  simpa [S,sdiff_eq] using hK.finite_sdiff_of_mem_codiscreteWithin hc

theorem finite_singularLocusGE [CompactSpace X]
    (hb : ∀ y, ¬ HasSmoothSupportAt s y → L.multiplicityAt s y ≤ m) :
    (singularLocusGE s m).Finite := by
  simpa using finite_inter_singularLocusGE e isCompact_univ (fun y _ ↦ hb y)

end LineCocycle

end ComplexGeometry
