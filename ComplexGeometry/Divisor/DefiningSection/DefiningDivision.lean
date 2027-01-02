module

public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.Divisor.Arc.ArcOrder
import ComplexGeometry.Divisor.Equation.LocalDivisibility
import ComplexGeometry.Manifold.Germ.AnalyticChart

/-!
# Division by a transverse section and the order of the quotient

A holomorphic section vanishing on a smooth hypersurface is divisible by
its defining section. The order along any holomorphic arc is additive,
including arcs contained in a zero locus.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections} {S : Set X} {c : ℂ → X}

theorem IsDefiningSection.dividesSection_iff [IsManifold 𝓘(ℂ,E) ∞ X]
    [FiniteDimensional ℂ E] (h : IsDefiningSection s S) :
    DividesSection s t ↔ ∀ x ∈ S, t.val x = 0 := by
  constructor
  · rintro ⟨u,rfl⟩ x hx
    change u.val x * s.val x = 0
    rw [(h.zero_iff x).mpr hx, mul_zero]
  intro ht
  apply dividesSection_of_local h.dense_ne_zero
  intro x
  obtain ⟨u,hu,he⟩ := (h.equation (L.mem_domain x)).divides
    (K.mem_sections_iff_at_index.mp t.property x) (by
      filter_upwards [(K.domain _).isOpen.mem_nhds (K.mem_domain x)] with y hy hys
      exact (K.coeff_eq_zero_iff t.val hy).mpr (ht y hys))
  exact ⟨u, eventually_contMDiffAt_scalar hu, he⟩

theorem orderAlong_mapSections (u : L.Hom K) (s : L.sections)
    (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ c 0) :
    K.orderAlong (u.mapSections s) c = (L.homLine K).orderAlong u c + L.orderAlong s c := by
  have hu := ((L.homLine K).mem_sections_iff_at_index.mp u.property (c 0)).comp 0 hc
  have hs := (L.mem_sections_iff_at_index.mp s.property (c 0)).comp 0 hc
  have he : (K.coeff (u.mapSections s).val (K.indexAt (c 0)) ∘ c) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ ((L.homLine K).coeff u.val ((L.homLine K).indexAt (c 0)) ∘ c) z *
        (L.coeff s.val (L.indexAt (c 0)) ∘ c) z := by
    filter_upwards [hc.continuousAt.eventually
      ((L.domain _).isOpen.mem_nhds (L.mem_domain (c 0)))] with z hz
    have hl := L.factor_ne_zero (L.mem_domain (c z)) hz
    simp only [comp_apply, homLine, tensor, power, coeff, zpow_neg, zpow_one]
    change _ * (u.val (c z) * s.val (c z)) = _
    field_simp
  exact (curveOrderAt_congr he).trans (curveOrderAt_mul hu hs)

end LineCocycle

end ComplexGeometry
