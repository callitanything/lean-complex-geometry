module

public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Divisor.Equation.LocalDivisibility
public import ComplexGeometry.Manifold.Germ.AnalyticChart

/-!
# Dividing by a section of the reduced support
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections} {c : ℂ → M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {Z : Set M}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem IsReducedSection.dense_nonzero (h : L.IsReducedSection s Z) :
    Dense {x | s.val x ≠ 0} := by
  intro x
  apply mem_closure_iff_frequently.mpr
  have hn := (h (L.indexAt x) x (L.mem_domain x)).nonzero
  have hd := (L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x)
  exact (hn.and_eventually hd).mono (fun y hy ↦
    ((L.coeff_eq_zero_iff s.val hy.2).not.mp hy.1))

/-- A reduced equation divides exactly the sections that vanish on its support. -/
theorem IsReducedSection.dividesSection_iff (h : L.IsReducedSection s Z) :
    DividesSection s t ↔ ∀ x ∈ Z, t.val x = 0 := by
  constructor
  · rintro ⟨a, ha⟩ x hx
    have hs : s.val x = 0 := (h.eq_zero_iff x).mpr hx
    have hh := congrFun (congrArg Subtype.val ha) x
    simpa only [Hom.mapSections_apply, hs, mul_zero] using hh.symm
  · intro ht
    apply dividesSection_of_local h.dense_nonzero
    intro x
    have hk : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (K.coeff t.val (K.indexAt x)) x :=
      ((K.mem_sections_iff.mp t.property) (K.indexAt x) x (K.mem_domain x)).contMDiffAt
        ((K.domain (K.indexAt x)).isOpen.mem_nhds (K.mem_domain x))
    have hz : ∀ᶠ y in 𝓝 x, y ∈ Z → K.coeff t.val (K.indexAt x) y = 0 := by
      filter_upwards [(K.domain (K.indexAt x)).isOpen.mem_nhds (K.mem_domain x)] with y hy hyZ
      exact (K.coeff_eq_zero_iff t.val hy).mpr (ht y hyZ)
    obtain ⟨g, hg, he⟩ := (h (L.indexAt x) x (L.mem_domain x)).divides _ hk hz
    refine ⟨g, eventually_contMDiffAt_scalar hg, ?_⟩
    filter_upwards [he] with y hy
    change K.coeff t.val (K.indexAt x) y = L.coeff s.val (L.indexAt x) y * g y at hy
    simpa only [mul_comm] using hy

end LineCocycle

end ComplexGeometry
