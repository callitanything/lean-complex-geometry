module

public import ComplexGeometry.Curve.Divisor.ZeroDivisor
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Products and isomorphisms of zero divisors

Work with the locally finite divisor itself. Finiteness of the
whole zero set is unnecessary.
-/

public section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections}

theorem powSection_ne_zero (hs : s ≠ 0) (n : ℕ) : L.powSection s n ≠ 0 := by
  classical
  have hs' : s.val ≠ 0 := fun h ↦ hs (Subtype.ext h)
  obtain ⟨x, hx⟩ : ∃ x, s.val x ≠ 0 := by
    by_contra h
    apply hs'
    funext x
    simpa using (not_exists.mp h x)
  intro h
  have hh := congrFun (congrArg Subtype.val h) x
  exact pow_ne_zero n hx hh

theorem tensorSections_ne_zero [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [PreconnectedSpace M]
    (hs : s ≠ 0) (ht : t ≠ 0) : L.tensorSections K s t ≠ 0 := by
  intro h
  apply ht
  apply (L.tensorSections_injective K hs)
  simpa using h

section Curve

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [PreconnectedSpace B]
  {A : LineCocycle ℂ B ι} {D : LineCocycle ℂ B κ}
  {u : A.sections} {v : D.sections}

theorem zeroDivisor_powSection (hu : u ≠ 0) (n : ℕ) :
    (A.power n).zeroDivisor (A.powSection u n) (powSection_ne_zero hu n) =
      n • A.zeroDivisor u hu := by
  ext b
  rw [zeroDivisor_apply, A.vanishingOrder_powSection, ENat.toNat_mul]
  simp [zeroDivisor_apply]

/-- On a preconnected curve, zero divisors add under tensor products of nonzero sections. -/
theorem zeroDivisor_tensorSections (hu : u ≠ 0) (hv : v ≠ 0) :
    (A.tensor D).zeroDivisor (A.tensorSections D u v) (tensorSections_ne_zero hu hv) =
      A.zeroDivisor u hu + D.zeroDivisor v hv := by
  ext b
  rw [zeroDivisor_apply, A.vanishingOrder_tensorSections,
    ENat.toNat_add (A.vanishingOrder_ne_top hu b) (D.vanishingOrder_ne_top hv b)]
  simp [zeroDivisor_apply]

/-- A line isomorphism preserves the zero divisor of a nonzero section. -/
theorem Iso.zeroDivisor_eq (e : A.Iso D) (hu : u ≠ 0) :
    D.zeroDivisor (e.sectionsEquiv u) (e.sectionsEquiv.map_ne_zero_iff.mpr hu) =
      A.zeroDivisor u hu := by
  ext b
  simp only [zeroDivisor_apply, e.vanishingOrder_eq]

end Curve

end ComplexGeometry.LineCocycle
