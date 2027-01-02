module

public import ComplexGeometry.Curve.Germ.CurveOrder
public import ComplexGeometry.LineBundle.Section.Ratio
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Vanishing orders of sections on a curve

Take the order in one fixed frame around the point. Looking at the
preferred values alone would miss the transition functions.
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B]

namespace LineCocycle

variable {ι κ : Type*} (L : LineCocycle ℂ B ι) {K : LineCocycle ℂ B κ}
  {b : B}

/-- The order of the holomorphic coefficient in the frame selected at `b`. -/
@[expose] def vanishingOrder (s : L.sections) (b : B) : ℕ∞ :=
  curveOrderAt (L.coeff s.val (L.indexAt b)) b

/-- Any frame containing the point gives the same vanishing order. -/
theorem vanishingOrder_eq (s : L.sections) {i : ι} (hb : b ∈ L.domain i) :
    L.vanishingOrder s b = curveOrderAt (L.coeff s.val i) b := by
  let j := L.indexAt b
  have hj : b ∈ L.domain j := L.mem_domain b
  have hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (L.factor j i) b :=
    ((L.regular j i) b ⟨hj, hb⟩).contMDiffAt
      (((L.domain j).isOpen.inter (L.domain i).isOpen).mem_nhds ⟨hj, hb⟩)
  have hs := ((L.mem_sections_iff.mp s.property) j b hj).contMDiffAt
    ((L.domain j).isOpen.mem_nhds hj)
  have hne := L.factor_ne_zero hj hb
  have hfac : curveOrderAt (L.factor j i) b = 0 := (curveOrderAt_eq_zero hf).mpr hne
  have hchange : L.coeff s.val i =ᶠ[𝓝 b] fun x ↦ L.factor j i x * L.coeff s.val j x := by
    filter_upwards [(L.domain j).isOpen.mem_nhds hj, (L.domain i).isOpen.mem_nhds hb] with x hx hy
    exact L.coeff_change s.val hx hy
  change curveOrderAt (L.coeff s.val j) b = _
  rw [curveOrderAt_congr hchange, curveOrderAt_mul hf hs, hfac, zero_add]

/-- The order is zero exactly when the section is nonzero at the point. -/
theorem vanishingOrder_eq_zero (s : L.sections) :
    L.vanishingOrder s b = 0 ↔ s.val b ≠ 0 := by
  have hs := (L.mem_sections_iff_at_index.mp s.property) b
  rw [vanishingOrder, curveOrderAt_eq_zero hs, L.coeff_indexAt]

omit [IsManifold 𝓘(ℂ) ∞ B] in
/-- The order is infinite exactly when the section vanishes near the point. -/
theorem vanishingOrder_eq_top (s : L.sections) :
    L.vanishingOrder s b = ⊤ ↔ ∀ᶠ z in 𝓝 b, s.val z = 0 := by
  rw [vanishingOrder, curveOrderAt_eq_top]
  constructor
  · intro h
    filter_upwards [h, (L.domain (L.indexAt b)).isOpen.mem_nhds (L.mem_domain b)] with x hx hi
    exact (L.coeff_eq_zero_iff s.val hi).mp hx
  · intro h
    filter_upwards [h, (L.domain (L.indexAt b)).isOpen.mem_nhds (L.mem_domain b)] with x hx hi
    exact (L.coeff_eq_zero_iff s.val hi).mpr hx

theorem vanishingOrder_ne_top [PreconnectedSpace B] {s : L.sections} (hs : s ≠ 0) (b : B) :
    L.vanishingOrder s b ≠ ⊤ := by
  intro h
  apply hs
  exact L.eq_zero_of_eventuallyEq ((L.vanishingOrder_eq_top s).mp h)

theorem vanishingOrder_powSection (s : L.sections) (n : ℕ) (b : B) :
    (L.power n).vanishingOrder (L.powSection s n) b = (n : ℕ∞) * L.vanishingOrder s b := by
  have hs := (L.mem_sections_iff_at_index.mp s.property) b
  have he : (L.power n).coeff (L.powSection s n).val ((L.power n).indexAt b) =
      fun x ↦ L.coeff s.val (L.indexAt b) x ^ n := by
    funext x
    simp [coeff, power, powSection, mul_pow]
  change curveOrderAt _ b = _
  rw [he, curveOrderAt_pow hs]
  rfl

/-- Vanishing orders add under tensor products, including infinite orders. -/
theorem vanishingOrder_tensorSections (s : L.sections) (t : K.sections) (b : B) :
    (L.tensor K).vanishingOrder (L.tensorSections K s t) b =
      L.vanishingOrder s b + K.vanishingOrder t b := by
  have hs := (L.mem_sections_iff_at_index.mp s.property) b
  have ht := (K.mem_sections_iff_at_index.mp t.property) b
  have he : (L.tensor K).coeff (L.tensorSections K s t).val ((L.tensor K).indexAt b) =
      fun x ↦ L.coeff s.val (L.indexAt b) x * K.coeff t.val (K.indexAt b) x := by
    funext x
    exact L.tensor_coeff_mul K s.val t.val _ _ x
  change curveOrderAt _ b = _
  rw [he, curveOrderAt_mul hs ht]
  rfl

variable {L}

theorem Iso.vanishingOrder_eq (e : L.Iso K) (s : L.sections) (b : B) :
    K.vanishingOrder (e.sectionsEquiv s) b = L.vanishingOrder s b := by
  have hs := (L.mem_sections_iff_at_index.mp s.property) b
  have hm := ((L.homLine K).mem_sections_iff_at_index.mp e.hom.property) b
  have hne : (L.homLine K).coeff e.hom.val ((L.homLine K).indexAt b) b ≠ 0 := by
    intro h
    exact e.ne_zero b (((L.homLine K).coeff_eq_zero_iff e.hom.val ((L.homLine K).mem_domain b)).mp h)
  have he : K.coeff (e.sectionsEquiv s).val (K.indexAt b) =ᶠ[𝓝 b]
      fun x ↦ (L.homLine K).coeff e.hom.val ((L.homLine K).indexAt b) x *
        L.coeff s.val (L.indexAt b) x := by
    filter_upwards [(L.domain (L.indexAt b)).isOpen.mem_nhds (L.mem_domain b)] with x hx
    change K.coeff (e.sectionsEquiv s).val (K.indexAt b) x =
      (L.homLine K).coeff e.hom.val (L.indexAt b, K.indexAt b) x *
        L.coeff s.val (L.indexAt b) x
    rw [L.homLine_coeff]
    simp only [Iso.sectionsEquiv_apply, coeff]
    have hn := L.factor_ne_zero (L.mem_domain x) hx
    field_simp
  change curveOrderAt _ b = _
  rw [curveOrderAt_congr he, curveOrderAt_mul hm hs, (curveOrderAt_eq_zero hm).mpr hne, zero_add]
  rfl

end LineCocycle

end ComplexGeometry
