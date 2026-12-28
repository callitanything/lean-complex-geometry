module

public import ComplexGeometry.Divisor.Arc.ArcOrder
public import ComplexGeometry.LineBundle.Section.AssociatedSections

/-!
# The order of a line morphism on an arc
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections} {c : ℂ → M}

theorem Hom.orderAlong_mapSections (a : L.Hom K) (u : L.sections)
    (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0) :
    K.orderAlong (a.mapSections u) c =
      (L.homLine K).orderAlong a c + L.orderAlong u c := by
  have hu := ((L.mem_sections_iff_at_index.mp u.property) (c 0)).comp 0 hc
  have ha := (((L.homLine K).mem_sections_iff_at_index.mp a.property) (c 0)).comp 0 hc
  have he : (K.coeff (a.mapSections u).val (K.indexAt (c 0)) ∘ c) =ᶠ[𝓝 (0 : ℂ)]
      (fun z ↦ ((L.homLine K).coeff a.val ((L.homLine K).indexAt (c 0)) ∘ c) z *
        (L.coeff u.val (L.indexAt (c 0)) ∘ c) z) := by
    have hh := hc.continuousAt.eventually
      ((L.domain (L.indexAt (c 0))).isOpen.mem_nhds (L.mem_domain (c 0)))
    filter_upwards [hh] with z hz
    change K.coeff (a.mapSections u).val (K.indexAt (c 0)) (c z) =
      (L.homLine K).coeff a.val (L.indexAt (c 0), K.indexAt (c 0)) (c z) *
        L.coeff u.val (L.indexAt (c 0)) (c z)
    rw [L.homLine_coeff]
    simp only [Hom.mapSections_apply, coeff]
    have hn := L.factor_ne_zero (L.mem_domain (c z)) hz
    field_simp
  change curveOrderAt _ 0 = _
  rw [curveOrderAt_congr he, curveOrderAt_mul ha hu]
  rfl

theorem orderAlong_ne_top_of_eventually_ne_zero
    (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0)
    (hs : ∀ᶠ z in 𝓝[≠] (0 : ℂ), s.val (c z) ≠ 0) :
    L.orderAlong s c ≠ ⊤ := by
  intro htop
  have hz : ∀ᶠ z in 𝓝[≠] (0 : ℂ), L.coeff s.val (L.indexAt (c 0)) (c z) = 0 :=
    (curveOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds
  have hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), c z ∈ L.domain (L.indexAt (c 0)) :=
    (hc.continuousAt.eventually
      ((L.domain (L.indexAt (c 0))).isOpen.mem_nhds (L.mem_domain (c 0)))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨z, hz, hd, hs⟩ := (hz.and (hd.and hs)).exists
  exact hs ((L.coeff_eq_zero_iff s.val hd).mp hz)

end LineCocycle

end ComplexGeometry
