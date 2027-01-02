module

import ComplexGeometry.Divisor.Meridian.TransversePeriods
import ComplexGeometry.Topology.Cohomology.Integral.RationalPeriods
public import ComplexGeometry.Divisor.Meridian.TransverseMeridian
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap

/-!
# Independence of positive meridians in a complement

Nonzero diagonal periods give linear independence over both the
integers and the rationals. The lower bound on the first Betti number
does not require any restriction on the ambient first homology.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E J : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {ι : J → Type*}
  {L : ∀ i, LineCocycle E M (ι i)} {s : ∀ i, (L i).sections} {V : Opens M}
variable [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [CompactSpace M]
  (hb : bettiNumber M 2 = 0)

include hb

theorem linearIndependent_rational_transverseMeridians
    (hV : ∀ x ∈ V, ∀ i, (s i).val x ≠ 0) (u : J → FirstHomology V)
    (hu : ∀ i, u i ∈ transverseMeridians L s V i) :
    LinearIndependent ℚ (fun i ↦ IntegralHomology.toRational V 1 (u i)) := by
  obtain ⟨n, hn, c, ⟨a⟩⟩ := exists_logClasses_of_bettiNumber_eq_zero hb hV
  apply Singular.linearIndependent_of_diagonal_periods (fun i ↦ (a i).singularClass) u
  · intro i
    change (a i).periods (u i) ≠ 0
    rw [periods_transverseMeridian a (hu i)]
    exact neg_ne_zero.mpr (by exact_mod_cast hn.ne')
  · intro i j hij
    change (a i).periods (u j) = 0
    exact periods_transverseMeridian_of_ne a (hu j) hij

theorem linearIndependent_transverseMeridians
    (hV : ∀ x ∈ V, ∀ i, (s i).val x ≠ 0) (u : J → FirstHomology V)
    (hu : ∀ i, u i ∈ transverseMeridians L s V i) :
    LinearIndependent ℤ u := by
  apply LinearIndependent.of_comp (IntegralHomology.toRational V 1)
  exact (linearIndependent_rational_transverseMeridians hb hV u hu).restrict_scalars' ℤ

theorem HasTransverseArcs.card_le_firstBettiNumber [Finite J] [CompleteSpace E]
    (h : HasTransverseArcs L s) (hV : ∀ x, x ∈ V ↔ ∀ i, (s i).val x ≠ 0) :
    (Nat.card J : ℕ∞) ≤ firstBettiNumber V := by
  classical
  have hex (i : J) : (transverseMeridians L s V i).Nonempty :=
    h.nonempty_transverseMeridians hV i
  choose u hu using hex
  have hind := linearIndependent_rational_transverseMeridians hb
    (fun x hx i ↦ (hV x).mp hx i) u hu
  have hcard := Cardinal.toENat.monotone hind.cardinal_lift_le_rank
  simpa [Cardinal.toENat_lift, Cardinal.toENat_mk, ENat.card_eq_coe_natCard,
    firstBettiNumber, bettiNumber_eq_rank_rational] using hcard

end ComplexGeometry.LineCocycle
