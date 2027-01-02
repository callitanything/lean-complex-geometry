module

import ComplexGeometry.Surface.Divisor.Connected.ResidualIntersection
public import ComplexGeometry.Divisor.Multiplicity.MaximalVanishing
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorDegree
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# Numerical connectedness of compact effective divisors on complex surfaces
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))
  [T2Space X] (d : finrank ℂ E = 2)
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  (H : IsDivisorLine s A) {u : moduleCohomology A 0}

/-- An m-connected curve is nonempty and every decomposition into two
nonempty effective summands has intersection at least m. The two
summands may share irreducible components. -/
def IsMConnected (m : ℤ) : Prop :=
  (∃ x, s.val x = 0) ∧
  ∀ {μ : Type} {J : LineCocycle E X μ} (t : J.sections) (f : J.Hom L)
    (he : f.mapSections t = s), (∃ x, t.val x = 0) → (∃ x, f.val x = 0) →
    m ≤ (D.residual he).degree d J

/-- Numerical connectedness means 1-connectedness. -/
abbrev IsNumericallyConnected : Prop := D.IsMConnected d 1

theorem IsMConnected.mono {m n : ℤ} (h : D.IsMConnected d m) (hn : n ≤ m) :
    D.IsMConnected d n :=
  ⟨h.1,fun t f he ht hf ↦ hn.trans (h.2 t f he ht hf)⟩

theorem isMConnected_iff_intersectionNumber [CompactSpace X] (m : ℤ) :
    D.IsMConnected d m ↔ (∃ x, s.val x = 0) ∧
      ∀ {μ : Type} {J : LineCocycle E X μ} (t : J.sections) (f : J.Hom L),
        f.mapSections t = s → (∃ x, t.val x = 0) → (∃ x, f.val x = 0) →
        m ≤ J.intersectionNumber d (J.homLine L) := by
  simp only [IsMConnected,degree_eq_intersectionNumber]

theorem IsNumericallyConnected.nowhere_zero_of_maximal
    (h : D.IsNumericallyConnected d) (hle : ∀ j, D.multidegree d H j ≤ 0)
    (hu : u ≠ 0) {μ : Type} {J : LineCocycle E X μ} {t : J.sections} {f : J.Hom L}
    (ht : IsMaximalVanishing s u t f) (x : X) : t.val x ≠ 0 := by
  intro hx
  have hf := ht.vanishes.exists_zero_residual H hu ht.factor
  have h₁ := h.2 t f ht.factor ⟨x,hx⟩ hf
  exact Int.not_lt.mpr (D.residual_intersection_nonpos d H ht hle) h₁

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
