module

public import ComplexGeometry.Divisor.Meridian.TransverseLocus
import ComplexGeometry.AnalyticSet.Meridian.Kernel.ComponentMeridians
import ComplexGeometry.LineBundle.Section.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Meridians generating the integral kernel for a divisor complement

Use the open smooth parts of the individual equations, away from the
other components. The calculation needs connectedness of each part and
density of their union. No rank assumption is imposed here.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E J : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {ι : J → Type*}
  {L : ∀ i, LineCocycle E M (ι i)} {s : ∀ i, (L i).sections} {V : Opens M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [Finite J]
  [PreconnectedSpace M]
  (hv : ∀ x, x ∈ V ↔ ∀ i, (s i).val x ≠ 0)
  (hn : (V : Set M).Nonempty)
  (hc : ∀ i, IsConnected (transverseLocus L s i))
  (hd : (V : Set M)ᶜ ⊆ closure (⋃ i, transverseLocus L s i))

include hv

omit [PreconnectedSpace M] in
theorem isAnalyticComplement_nonzero_family : IsAnalyticComplement E ℂ V := by
  classical
  let : Fintype J := Fintype.ofFinite J
  let t := weightedSection L s (fun _ ↦ 1)
  have he : V = (⟨{x | t.val x ≠ 0}, (weightedTensor L (fun _ ↦ 1)).isOpen_nonzero t⟩ : Opens M) := by
    apply Opens.ext
    ext x
    change x ∈ V ↔ t.val x ≠ 0
    rw [hv x]
    change (∀ i, (s i).val x ≠ 0) ↔ (∏ i, (s i).val x ^ (1 : ℕ)) ≠ 0
    simp [Finset.prod_ne_zero_iff]
  rw [he]
  exact (weightedTensor L (fun _ ↦ 1)).isAnalyticComplement_nonzero t

include hn hc hd

theorem exists_transverseMeridians_ker :
    ∃ u : J → FirstHomology V, (∀ i, u i ∈ transverseMeridians L s V i) ∧
      (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, M))).ker =
        AddSubgroup.closure (Set.range u) := by
  classical
  have hm (i : J) (x : M) (hx : x ∈ transverseLocus L s i) :
      ∃ u ∈ transverseMeridians L s V i, IsLocalMeridian V x u :=
    exists_localMeridian_of_mem_transverseLocus hv hx
  have hex (i : J) : ∃ x ∈ transverseLocus L s i,
      ∃ u ∈ transverseMeridians L s V i, IsLocalMeridian V x u := by
    obtain ⟨x, hx⟩ := (hc i).nonempty
    exact ⟨x, hx, hm i x hx⟩
  choose x hx u hu hul using hex
  refine ⟨u, hu, ?_⟩
  apply (isAnalyticComplement_nonzero_family hv).ker_firstHomology_map_eq_closure_localMeridians hn
    (fun i ↦ (hc i).isPreconnected) ?_ hd ?_ ?_ ?_
  · intro i y hy hyV
    exact (hv y).mp hyV i (eq_zero_of_mem_transverseLocus hy)
  · intro i y hy
    obtain ⟨v, _, hv⟩ := hm i y hy
    exact ⟨v, hv⟩
  · intro i
    exact ⟨x i, hx i, hul i⟩
  · intro i
    exact transverseMeridians_subset_fillingMeridians (fun x hx ↦ (hv x).mp hx) i (hu i)

end ComplexGeometry.LineCocycle
