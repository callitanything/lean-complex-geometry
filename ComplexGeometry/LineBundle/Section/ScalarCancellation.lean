module

public import ComplexGeometry.LineBundle.Section.ScalarSection
import ComplexGeometry.Divisor.Equation.LocalDivisibility

/-!
# Canceling a scalar coefficient

When the two scalar functions have no common zero, a scalar equation
exhibits a local quotient at each zero of the first.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}

theorem scalarSection_divides_of_smul_eq (hd : Dense {x | T x ≠ 0})
    (hH : ∀ x, T x = 0 → H x ≠ 0) (he : T • v = H • u) :
    DividesSection (scalarSection T) u := by
  apply dividesSection_of_local hd
  intro x
  let i := L.indexAt x
  have hdom : ∀ᶠ z in 𝓝 x, z ∈ L.domain i :=
    (L.domain i).isOpen.mem_nhds (L.mem_domain x)
  have hreg (w : L.sections) {z : M} (hz : z ∈ L.domain i) :
      ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (L.coeff w.val i) z :=
    ((L.mem_sections_iff.mp w.property) i z hz).contMDiffAt ((L.domain i).isOpen.mem_nhds hz)
  by_cases ht : T x = 0
  · let g : M → ℂ := fun z ↦ L.coeff v.val i z / H z
    have hn := (H.contMDiff x).continuousAt.eventually_ne (hH x ht)
    refine ⟨g, ?_, ?_⟩
    · filter_upwards [hdom, hn] with z hz hH0
      exact (hreg v hz).div₀ (H.contMDiff z) hH0
    · filter_upwards [hn] with z hH0
      have hh := congrFun (congrArg Subtype.val he) z
      simp only [sections_smul_apply] at hh
      have hc : (trivial E M).coeff (scalarSection T).val ((trivial E M).indexAt x) z = T z := by
        simp [coeff, trivial, scalarSection]
      rw [hc]
      change L.coeff u.val i z = g z * T z
      simp only [g, coeff, div_eq_mul_inv]
      field_simp
      linear_combination -(L.factor (L.indexAt z) i z) * hh
  · let g : M → ℂ := fun z ↦ L.coeff u.val i z / T z
    have hn := (T.contMDiff x).continuousAt.eventually_ne ht
    refine ⟨g, ?_, ?_⟩
    · filter_upwards [hdom, hn] with z hz hT0
      exact (hreg u hz).div₀ (T.contMDiff z) hT0
    · filter_upwards [hn] with z hT0
      have hc : (trivial E M).coeff (scalarSection T).val ((trivial E M).indexAt x) z = T z := by
        simp [coeff, trivial, scalarSection]
      rw [hc]
      change L.coeff u.val i z = g z * T z
      exact (div_mul_cancel₀ _ hT0).symm

theorem exists_smul_eq_of_divides_scalar (h : DividesSection u (scalarSection T))
    (v : L.sections) :
    ∃ g : HolomorphicFunction E M, T • v = g • u := by
  obtain ⟨a, ha⟩ := h
  let g : HolomorphicFunction E M := ⟨(a.mapSections v).val,
    mem_trivial_sections_iff.mp (a.mapSections v).property⟩
  refine ⟨g, ?_⟩
  apply Subtype.ext
  funext x
  have hh := congrFun (congrArg Subtype.val ha) x
  change a.val x * u.val x = T x at hh
  change T x * v.val x = (a.val x * v.val x) * u.val x
  rw [← hh]
  ring

end ComplexGeometry.LineCocycle
