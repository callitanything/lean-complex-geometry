module

import ComplexGeometry.Divisor.Arc.FiniteArc
public import Mathlib.Data.ENat.Lattice
public import ComplexGeometry.Divisor.Arc.ArcOrder

/-!
# The point multiplicity of a holomorphic section

The least order over parametrized analytic discs is intrinsic and also
makes sense for the zero section.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

/-- The order of the divisor of a section at a point, with infinity for a zero germ. -/
def multiplicityAt (L : LineCocycle E X ι) (s : L.sections) (x : X) : ℕ∞ :=
  sInf {d | ∃ c : ℂ → X, c 0 = x ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ c 0 ∧ L.orderAlong s c = d}

theorem exists_orderAlong_eq_multiplicityAt (s : L.sections) (x : X) :
    ∃ c : ℂ → X, c 0 = x ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ c 0 ∧
      L.orderAlong s c = L.multiplicityAt s x := by
  let U : Set ℕ∞ := {d | ∃ c : ℂ → X, c 0 = x ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ c 0 ∧
    L.orderAlong s c = d}
  have hU : U.Nonempty := ⟨_,fun _ ↦ x,rfl,contMDiffAt_const,rfl⟩
  exact csInf_mem hU

theorem multiplicityAt_le_orderAlong (s : L.sections) {c : ℂ → X}
    (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ c 0) :
    L.multiplicityAt s (c 0) ≤ L.orderAlong s c :=
  sInf_le (show ∃ d : ℂ → X, d 0 = c 0 ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ d 0 ∧
    L.orderAlong s d = L.orderAlong s c from ⟨c,rfl,hc,rfl⟩)

theorem multiplicityAt_eq_zero (s : L.sections) (x : X) :
    L.multiplicityAt s x = 0 ↔ s.val x ≠ 0 := by
  obtain ⟨c,h0,hc,h⟩ := exists_orderAlong_eq_multiplicityAt s x
  rw [← h,orderAlong_eq_zero hc,h0]

theorem multiplicityAt_pos (s : L.sections) (x : X) :
    0 < L.multiplicityAt s x ↔ s.val x = 0 := by
  rw [pos_iff_ne_zero,ne_eq,multiplicityAt_eq_zero,not_ne_iff]

theorem multiplicityAt_ne_top [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
    [PreconnectedSpace X] (hs : s ≠ 0) (x : X) :
    L.multiplicityAt s x ≠ ⊤ := by
  obtain ⟨c,h0,hc,ht⟩ := exists_orderAlong_ne_top hs x
  rw [← h0]
  exact (lt_of_le_of_lt (multiplicityAt_le_orderAlong s hc) (lt_top_iff_ne_top.mpr ht)).ne

theorem DividesSection.le_multiplicityAt (h : DividesSection s t) (x : X) :
    L.multiplicityAt s x ≤ K.multiplicityAt t x := by
  obtain ⟨c,h0,hc,ho⟩ := exists_orderAlong_eq_multiplicityAt t x
  exact (h0 ▸ multiplicityAt_le_orderAlong s hc : L.multiplicityAt s x ≤ L.orderAlong s c).trans
    ((h.le_orderAlong hc).trans_eq ho)

end LineCocycle

end ComplexGeometry
