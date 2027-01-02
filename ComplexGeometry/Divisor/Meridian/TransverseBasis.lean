module

import ComplexGeometry.Divisor.Meridian.TransverseSpan
import ComplexGeometry.Divisor.Meridian.IndependentMeridians
public import ComplexGeometry.Divisor.Meridian.TransverseLocus
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap

/-!
# Meridian bases in the complement of an effective divisor

At this stage components are specified by sections with connected
transverse loci, jointly dense in their union of zero sets. The
integral version needs vanishing of integral first homology.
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
  [T2Space M] [CompactSpace M] (hb : bettiNumber M 2 = 0)

include hv hn hc hd hb

theorem exists_basis_transverseMeridians [Subsingleton (FirstHomology M)] :
    ∃ b : Module.Basis J ℤ (FirstHomology V), ∀ i, b i ∈ transverseMeridians L s V i := by
  obtain ⟨u, hu, hs⟩ := exists_transverseMeridians_span hv hn hc hd
  have hi := linearIndependent_transverseMeridians hb (fun x hx i ↦ (hv x).mp hx i) u hu
  refine ⟨Module.Basis.mk hi (ge_of_eq hs), ?_⟩
  intro i
  simpa only [Module.Basis.mk_apply] using hu i

theorem exists_rationalBasis_transverseMeridians (hb₁ : firstBettiNumber M = 0) :
    ∃ (u : J → FirstHomology V) (b : Module.Basis J ℚ (RationalHomology V 1)),
      (∀ i, u i ∈ transverseMeridians L s V i) ∧
      ∀ i, b i = IntegralHomology.toRational V 1 (u i) := by
  obtain ⟨u, hu, hs⟩ := exists_transverseMeridians_span_rational hv hn hc hd hb₁
  have hi := linearIndependent_rational_transverseMeridians hb (fun x hx i ↦ (hv x).mp hx i) u hu
  refine ⟨u, Module.Basis.mk hi (ge_of_eq hs), hu, ?_⟩
  intro i
  exact Module.Basis.mk_apply _ _ _

theorem firstBettiNumber_eq_card_of_transverseLoci (hb₁ : firstBettiNumber M = 0) :
    firstBettiNumber V = (Nat.card J : ℕ∞) := by
  obtain ⟨u, b, hu, hbu⟩ := exists_rationalBasis_transverseMeridians hv hn hc hd hb hb₁
  have hr := congrArg Cardinal.toENat b.mk_eq_rank
  simpa [Cardinal.toENat_lift, Cardinal.toENat_mk, ENat.card_eq_coe_natCard,
    firstBettiNumber, bettiNumber_eq_rank_rational] using hr.symm

end ComplexGeometry.LineCocycle
