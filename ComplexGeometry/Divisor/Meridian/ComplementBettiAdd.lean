module

import ComplexGeometry.Topology.Betti.KernelRank
import ComplexGeometry.Divisor.Meridian.TorsionMeridians
import ComplexGeometry.Divisor.Meridian.TransverseKernel
import ComplexGeometry.AnalyticSet.Complement.AnalyticHomology
public import ComplexGeometry.Divisor.Meridian.TransverseLocus
public import ComplexGeometry.LineBundle.Chern.Basic

/-!
# The first Betti number of a complement with torsion divisor classes
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E J : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {ι : J → Type*}
  {L : ∀ i, LineCocycle E M (ι i)} {s : ∀ i, (L i).sections} {V : Opens M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] [ParacompactSpace M] [PreconnectedSpace M] [Finite J]
  (ht : ∀ i, ∃ n : ℕ, 0 < n ∧ n • (L i).firstChern = 0)
  (hv : ∀ x, x ∈ V ↔ ∀ i, (s i).val x ≠ 0)
  (hn : (V : Set M).Nonempty)
  (hc : ∀ i, IsConnected (transverseLocus L s i))
  (hd : (V : Set M)ᶜ ⊆ closure (⋃ i, transverseLocus L s i))

include ht hv hn hc hd

/-- Adding back each connected transverse locus removes one rational
generator, allowing arbitrary first homology of the ambient manifold. -/
theorem firstBettiNumber_eq_add_of_transverseLoci :
    firstBettiNumber V = firstBettiNumber M + (Nat.card J : ℕ∞) := by
  obtain ⟨u,hu,hker⟩ := exists_transverseMeridians_ker hv hn hc hd
  have hs := (isAnalyticComplement_nonzero_family hv).surjective_firstHomology_map hn
  exact bettiNumber_eq_add_of_independent_kernel
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(V,M)) 1 hs u hker
    (linearIndependent_meridians_of_torsion_firstChern ht (fun x hx ↦ (hv x).mp hx) u hu)

end ComplexGeometry.LineCocycle
