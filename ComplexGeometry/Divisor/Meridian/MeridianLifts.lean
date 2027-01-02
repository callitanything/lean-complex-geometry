module

import ComplexGeometry.Divisor.Meridian.TransverseSpan
import ComplexGeometry.Divisor.Meridian.TransversePeriods
import ComplexGeometry.LineBundle.Log.Period.LogPeriodLifts
public import ComplexGeometry.Divisor.Meridian.TransverseLocus
public import ComplexGeometry.LineBundle.Log.LogClass
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic

/-!
# Lifting rational cohomology from a divisor complement

The lifts in holomorphic cohomology are rational combinations of
classes of transition logarithms. The choice of a common power and
logarithms can be made before the rational class is specified.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E J : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {ι : J → Type*}
  {L : ∀ i, LineCocycle E M (ι i)} {s : ∀ i, (L i).sections} {V : Opens M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [Fintype J]
  [PreconnectedSpace M]
  (hv : ∀ x, x ∈ V ↔ ∀ i, (s i).val x ≠ 0)
  (hn : (V : Set M).Nonempty)
  (hc : ∀ i, IsConnected (transverseLocus L s i))
  (hd : (V : Set M)ᶜ ⊆ closure (⋃ i, transverseLocus L s i))
  [T2Space M] [CompactSpace M] (hb : bettiNumber M 2 = 0)
  (hb₁ : firstBettiNumber M = 0) [ParacompactSpace V]

include hv hn hc hd hb hb₁

theorem exists_logAtlas_lifting_rationalClasses :
    ∃ n : ℕ, 0 < n ∧ ∃ c : ∀ i, ((L i).power n).LogAtlas,
      ∀ x : RationalCohomology V 1, ∃ q : J → ℚ,
        rationalToHolomorphic E V 1 x =
          holomorphicCohomologyPullback (contMDiff_subtypeVal (U := V)) 1
            (∑ i, (q i : ℂ) • (c i).holomorphicClass) := by
  obtain ⟨u, hu, hspan⟩ := exists_transverseMeridians_span_rational hv hn hc hd hb₁
  obtain ⟨n, hnpos, c, ⟨a⟩⟩ := exists_logClasses_of_bettiNumber_eq_zero hb
    (fun x hx ↦ (hv x).mp hx)
  refine ⟨n, hnpos, c, ?_⟩
  intro x
  apply LogAtlas.SectionLogs.exists_lift_of_diagonal a u ?_ ?_ hspan x
  · intro i
    rw [periods_transverseMeridian a (hu i)]
    exact neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hnpos))
  · intro i j hij
    exact periods_transverseMeridian_of_ne a (hu j) hij

theorem exists_lift_rationalToHolomorphic (x : RationalCohomology V 1) :
    ∃ y : holomorphicCohomology E M 1,
      holomorphicCohomologyPullback (contMDiff_subtypeVal (U := V)) 1 y =
        rationalToHolomorphic E V 1 x := by
  obtain ⟨n, hnpos, c, h⟩ := exists_logAtlas_lifting_rationalClasses hv hn hc hd hb hb₁
  obtain ⟨q, hq⟩ := h x
  exact ⟨∑ i, (q i : ℂ) • (c i).holomorphicClass, hq.symm⟩

end ComplexGeometry.LineCocycle
