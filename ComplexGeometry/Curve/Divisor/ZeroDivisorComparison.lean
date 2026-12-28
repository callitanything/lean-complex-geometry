module

public import ComplexGeometry.Divisor.Equation.LocalDivisibility
public import ComplexGeometry.Curve.Divisor.ZeroDivisorOperations
public import ComplexGeometry.Curve.Germ.CurveFactor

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

variable [PreconnectedSpace B]

theorem dividesSection_iff_zeroDivisor_le (hs : s ≠ 0) (ht : t ≠ 0) :
    DividesSection s t ↔ L.zeroDivisor s hs ≤ K.zeroDivisor t ht := by
  rw [L.zeroDivisor_le_iff hs ht]
  exact dividesSection_iff_vanishingOrder_le (L.dense_nonzero hs)

theorem zeroDivisor_eq_iff_iso (hs : s ≠ 0) (ht : t ≠ 0) :
    L.zeroDivisor s hs = K.zeroDivisor t ht ↔
      ∃ e : L.Iso K, e.sectionsEquiv s = t := by
  constructor
  · intro h
    have hst : DividesSection s t := (dividesSection_iff_zeroDivisor_le hs ht).mpr h.le
    have hts : DividesSection t s := (dividesSection_iff_zeroDivisor_le ht hs).mpr h.ge
    exact hst.exists_iso hts (L.dense_nonzero hs)
  · rintro ⟨e, he⟩
    have hh := e.zeroDivisor_eq hs
    simpa only [he] using hh.symm

end LineCocycle

end ComplexGeometry
