module

import ComplexGeometry.Divisor.Equation.LocalDivisibility
import ComplexGeometry.Curve.Germ.CurveFactor
import ComplexGeometry.LineBundle.Section.AssociatedIso
public import ComplexGeometry.Curve.Divisor.ZeroDivisor
public import ComplexGeometry.LineBundle.Morphism.Divisibility
import ComplexGeometry.Curve.Germ.CurveDivisibility
import ComplexGeometry.Curve.Germ.VanishingOrderMap
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Divisor comparisons on curves and maps of lines

Pointwise order inequalities imply existence of a global holomorphic
map. Equality gives an isomorphism matching the two sections.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B]

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle ℂ B ι} {K : LineCocycle ℂ B κ}
  {s : L.sections} {t : K.sections}

theorem dividesSection_iff_vanishingOrder_le (hs : Dense {x | s.val x ≠ 0}) :
    DividesSection s t ↔ ∀ b, L.vanishingOrder s b ≤ K.vanishingOrder t b := by
  constructor
  · rintro ⟨a, rfl⟩ b
    exact a.vanishingOrder_le s b
  · intro h
    apply dividesSection_of_local hs
    intro b
    have hsf := (L.mem_sections_iff_at_index.mp s.property) b
    have htf := (K.mem_sections_iff_at_index.mp t.property) b
    have hh : curveOrderAt (L.coeff s.val (L.indexAt b)) b ≤
        curveOrderAt (K.coeff t.val (K.indexAt b)) b := h b
    obtain ⟨g, hg, he⟩ := (curveOrderAt_le_iff hsf htf).mp hh
    exact ⟨g, eventually_contMDiffAt_curve hg, he⟩

/-- Two sections with dense nonzero loci have the same zero divisor exactly
when a unique line isomorphism sends the first section to the second. -/
theorem zeroDivisorOfDense_eq_iff_existsUnique_iso
    (hs : Dense {x | s.val x ≠ 0}) (ht : Dense {x | t.val x ≠ 0}) :
    L.zeroDivisorOfDense s hs = K.zeroDivisorOfDense t ht ↔
      ∃! e : L.Iso K, e.sectionsEquiv s = t := by
  constructor
  · intro h
    have hst : DividesSection s t := (dividesSection_iff_vanishingOrder_le hs).mpr
      ((L.zeroDivisorOfDense_le_iff hs ht).mp h.le)
    have hts : DividesSection t s := (dividesSection_iff_vanishingOrder_le ht).mpr
      ((K.zeroDivisorOfDense_le_iff ht hs).mp h.ge)
    obtain ⟨e,he⟩ := hst.exists_iso hts hs
    exact ⟨e,he,fun d hd ↦ iso_eq_of_dense hs (hd.trans he.symm)⟩
  · rintro ⟨e,he,_⟩
    ext b
    rw [L.zeroDivisorOfDense_apply hs, K.zeroDivisorOfDense_apply ht]
    have h := e.vanishingOrder_eq s b
    rw [he] at h
    rw [h]

variable [PreconnectedSpace B]

theorem dividesSection_iff_zeroDivisor_le (hs : s ≠ 0) (ht : t ≠ 0) :
    DividesSection s t ↔ L.zeroDivisor s hs ≤ K.zeroDivisor t ht := by
  rw [L.zeroDivisor_le_iff hs ht]
  exact dividesSection_iff_vanishingOrder_le (L.dense_nonzero hs)

theorem zeroDivisor_eq_iff_iso (hs : s ≠ 0) (ht : t ≠ 0) :
    L.zeroDivisor s hs = K.zeroDivisor t ht ↔
      ∃ e : L.Iso K, e.sectionsEquiv s = t := by
  have h := zeroDivisorOfDense_eq_iff_existsUnique_iso (L.dense_nonzero hs) (K.dense_nonzero ht)
  constructor
  · intro heq
    exact (h.mp heq).exists
  · rintro ⟨e,he⟩
    apply h.mpr
    exact ⟨e,he,fun d hd ↦ iso_eq_of_dense (L.dense_nonzero hs) (hd.trans he.symm)⟩

end LineCocycle

end ComplexGeometry
