module

public import ComplexGeometry.Divisor.Meridian.TransverseMeridian
import ComplexGeometry.AnalyticSet.Meridian.Local.TransverseLocalMeridian
import ComplexGeometry.LineBundle.Section.AssociatedSections
public import ComplexGeometry.AnalyticSet.Meridian.Local.LocalMeridian
import ComplexGeometry.LineBundle.Section.Identity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Transverse points of a family of effective divisors

Away from all other components, a simple zero is detected by the
existence of a holomorphic arc of order one. At such a point one can
take a local generator that is also a positively oriented meridian.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E J : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {ι : J → Type*}
  {L : ∀ i, LineCocycle E M (ι i)} {s : ∀ i, (L i).sections} {V : Opens M}

/-- The smooth part detected by the local equation, off the other components. -/
def transverseLocus (L : ∀ i, LineCocycle E M (ι i)) (s : ∀ i, (L i).sections)
    (i : J) : Set M :=
  {x | (∀ k, k ≠ i → (s k).val x ≠ 0) ∧
    ∃ d : ℂ → M, d 0 = x ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ d 0 ∧ (L i).orderAlong (s i) d = 1}

theorem eq_zero_of_mem_transverseLocus {i : J} {x : M}
    (hx : x ∈ transverseLocus L s i) : (s i).val x = 0 := by
  obtain ⟨_, d, hd0, hd, ho⟩ := hx
  by_contra hn
  have hz : (s i).val (d 0) ≠ 0 := by simpa [hd0] using hn
  have hh := ((L i).orderAlong_eq_zero hd).mpr hz
  rw [ho] at hh
  exact one_ne_zero hh

theorem hasTransverseArcs_iff_nonempty_transverseLocus :
    HasTransverseArcs L s ↔ ∀ i, (transverseLocus L s i).Nonempty := by
  constructor
  · intro h i
    obtain ⟨d, hd, ho, hn⟩ := h i
    exact ⟨d 0, hn, d, rfl, hd, ho⟩
  · intro h i
    obtain ⟨x, hn, d, hd0, hd, ho⟩ := h i
    exact ⟨d, hd, ho, by simpa [hd0] using hn⟩

theorem exists_localMeridian_of_mem_transverseLocus [Finite J]
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    (hv : ∀ x, x ∈ V ↔ ∀ i, (s i).val x ≠ 0)
    {i : J} {x : M} (hx : x ∈ transverseLocus L s i) :
    ∃ u ∈ transverseMeridians L s V i, IsLocalMeridian V x u := by
  classical
  obtain ⟨hother, c, hc0, hc, ho⟩ := hx
  let g := (L i).coeff (s i).val ((L i).indexAt x)
  have hdom : x ∈ (L i).domain ((L i).indexAt x) := (L i).mem_domain x
  have hg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ g x :=
    ((L i).mem_sections_iff_at_index.mp (s i).property) x
  have hoth : ∀ᶠ y in 𝓝 x, ∀ k : J, k ≠ i → (s k).val y ≠ 0 := by
    apply eventually_all.mpr
    intro k
    by_cases hki : k = i
    · simp [hki]
    · filter_upwards [((L k).isOpen_nonzero (s k)).mem_nhds (hother k hki)] with y hy _
      exact hy
  have hv' : ∀ᶠ y in 𝓝 x, y ∈ V ↔ g y ≠ 0 := by
    filter_upwards [hoth, ((L i).domain ((L i).indexAt x)).isOpen.mem_nhds hdom] with y hy hyd
    rw [hv y]
    change (∀ k, (s k).val y ≠ 0) ↔ (L i).coeff (s i).val ((L i).indexAt x) y ≠ 0
    constructor
    · intro ha
      exact ((L i).coeff_eq_zero_iff (s i).val hyd).not.mpr (ha i)
    · intro hi k
      by_cases hki : k = i
      · subst k
        exact ((L i).coeff_eq_zero_iff (s i).val hyd).not.mp hi
      · exact hy k hki
  have ho' : analyticOrderAt (g ∘ c) 0 = 1 := by
    rw [← (L i).orderAlong_eq_of_mem_domain (s i) hc (by simpa [hc0] using hdom)]
    exact ho
  obtain ⟨d, hd0, hd, hord, j, hj, hlocal⟩ :=
    exists_localMeridian_of_transverse_arc hg hv' hc hc0 ho'
  have hdAt := hd.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have hdi : (L i).orderAlong (s i) d = 1 := by
    rw [(L i).orderAlong_eq_of_mem_domain (s i) hdAt (by simpa [hd0] using hdom)]
    exact hord
  refine ⟨UpperDisc.meridian j, ⟨d, hd, hdi, ?_, j, hj, rfl⟩, hlocal⟩
  simpa [hd0] using hother

end ComplexGeometry.LineCocycle
