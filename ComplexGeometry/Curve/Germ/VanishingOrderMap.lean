module

public import ComplexGeometry.Curve.Germ.VanishingOrder
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Orders, ratios and morphisms of lines

In a common neighborhood the denominator of a regular ratio is a
unit. The map on sections is computed in fixed source and target frames.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B]

namespace LineCocycle

variable {ι κ : Type*} (L : LineCocycle ℂ B ι) {K : LineCocycle ℂ B κ}
  {b : B}

theorem curveOrderAt_div (s t : L.sections) (ht : t.val b ≠ 0) :
    curveOrderAt (fun z ↦ s.val z / t.val z) b = L.vanishingOrder s b := by
  let i := L.indexAt b
  have hb : b ∈ L.domain i := L.mem_domain b
  have htn := ((L.mem_sections_iff.mp t.property) i b hb).contMDiffAt
    ((L.domain i).isOpen.mem_nhds hb)
  have ht' : L.coeff t.val i b ≠ 0 := by
    intro h
    exact ht ((L.coeff_eq_zero_iff t.val hb).mp h)
  have he : L.coeff s.val i =ᶠ[𝓝 b]
      fun z ↦ (s.val z / t.val z) * L.coeff t.val i z := by
    filter_upwards [(isOpen_nonzero t).mem_nhds ht] with z hz
    simp only [coeff]
    field_simp
  change _ = curveOrderAt (L.coeff s.val i) b
  rw [curveOrderAt_congr he, curveOrderAt_mul (L.contMDiffAt_div s t ht) htn,
    (curveOrderAt_eq_zero htn).mpr ht', add_zero]

variable {L}

theorem Hom.vanishingOrder_mapSections (a : L.Hom K) (s : L.sections) (b : B) :
    K.vanishingOrder (a.mapSections s) b =
      (L.homLine K).vanishingOrder a b + L.vanishingOrder s b := by
  have hs := (L.mem_sections_iff_at_index.mp s.property) b
  have hm := ((L.homLine K).mem_sections_iff_at_index.mp a.property) b
  have he : K.coeff (a.mapSections s).val (K.indexAt b) =ᶠ[𝓝 b]
      fun x ↦ (L.homLine K).coeff a.val ((L.homLine K).indexAt b) x *
        L.coeff s.val (L.indexAt b) x := by
    filter_upwards [(L.domain (L.indexAt b)).isOpen.mem_nhds (L.mem_domain b)] with x hx
    change K.coeff (a.mapSections s).val (K.indexAt b) x =
      (L.homLine K).coeff a.val (L.indexAt b, K.indexAt b) x *
        L.coeff s.val (L.indexAt b) x
    rw [L.homLine_coeff]
    simp only [Hom.mapSections_apply, coeff]
    have hn := L.factor_ne_zero (L.mem_domain x) hx
    field_simp
  change curveOrderAt _ b = _
  rw [curveOrderAt_congr he, curveOrderAt_mul hm hs]
  rfl

theorem Hom.vanishingOrder_le (a : L.Hom K) (s : L.sections) (b : B) :
    L.vanishingOrder s b ≤ K.vanishingOrder (a.mapSections s) b := by
  rw [a.vanishingOrder_mapSections s b]
  exact le_add_self

end LineCocycle

end ComplexGeometry
