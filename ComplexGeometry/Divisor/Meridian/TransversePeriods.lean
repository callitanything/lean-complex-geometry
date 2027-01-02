module

public import ComplexGeometry.Divisor.Meridian.TransverseMeridian
import ComplexGeometry.LineBundle.Log.Section.SectionLogOrder
import ComplexGeometry.LineBundle.Log.LogChern
public import ComplexGeometry.LineBundle.Log.Section.SectionLogWinding

/-!
# Integral classes with prescribed diagonal periods

The order formula evaluates each logarithm class on every transverse
meridian. On a compact manifold with vanishing second Betti number one
exponent suffices for all the components.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E J : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {ι : J → Type*}
  {L : ∀ i, LineCocycle E M (ι i)} {s : ∀ i, (L i).sections} {V : Opens M}

variable {n : ℕ} {c : ∀ i, ((L i).power n).LogAtlas}
  (a : ∀ i, (c i).SectionLogs ((L i).powSection (s i) n).val V)

theorem periods_transverseMeridian {j : J} {u : FirstHomology V}
    (hu : u ∈ transverseMeridians L s V j) : (a j).periods u = -(n : ℤ) := by
  obtain ⟨d, hd, hj, hk, p, hp, rfl⟩ := hu
  rw [(a j).periods_meridian_pow hd p hp, hj]
  simp

theorem periods_transverseMeridian_of_ne {i j : J} {u : FirstHomology V}
    (hu : u ∈ transverseMeridians L s V j) (hij : i ≠ j) : (a i).periods u = 0 := by
  obtain ⟨d, hd, hj, hk, p, hp, rfl⟩ := hu
  rw [(a i).periods_meridian_pow hd p hp]
  have hd0 := hd.contMDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  rw [((L i).orderAlong_eq_zero hd0).mpr (hk i hij)]
  simp

theorem exists_logClasses_of_bettiNumber_eq_zero [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M] (hb : bettiNumber M 2 = 0)
    (hV : ∀ x ∈ V, ∀ i, (s i).val x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : ∀ i, ((L i).power n).LogAtlas,
      Nonempty (∀ i, (c i).SectionLogs ((L i).powSection (s i) n).val V) := by
  classical
  obtain ⟨n, hn, hc⟩ := exists_uniform_logAtlas_power E M hb
  let c : ∀ i, ((L i).power n).LogAtlas := fun i ↦ (hc (L i)).some
  have ha (i : J) : Nonempty ((c i).SectionLogs ((L i).powSection (s i) n).val V) := by
    apply (c i).nonempty_sectionLogs_of_section
    intro x hx
    simpa only [powSection_apply] using pow_ne_zero n (hV x hx i)
  exact ⟨n, hn, c, ⟨fun i ↦ (ha i).some⟩⟩

end ComplexGeometry.LineCocycle
