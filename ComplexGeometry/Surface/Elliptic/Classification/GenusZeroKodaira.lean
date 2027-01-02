module

import ComplexGeometry.Surface.Elliptic.KodairaDimension.RationalCases
import ComplexGeometry.Surface.Elliptic.KodairaDimension.PositiveDegree
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound
import ComplexGeometry.Surface.Elliptic.KodairaDimension.GenusZero
import ComplexGeometry.Fibration.Canonical.CanonicalFiberFormula
import ComplexGeometry.Surface.Elliptic.KodairaDimension.DegreeZero
import ComplexGeometry.Surface.Elliptic.KodairaDimension.KodairaCriteria

/-!
# The two ends of the Kodaira dimension calculation over genus zero
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p) (hb : curveGenus B = 0)

include f hm hb

theorem kodaira_cases_of_genus_zero :
    kodairaDimension E X = ⊥ ∨ kodairaDimension E X = 0 ∨ kodairaDimension E X = 1 := by
  obtain ⟨_,_,_⟩ := f.base_properties
  obtain ⟨e,c,hd,hc,hg⟩ := f.exists_regularFiber
  rw [kodairaDimension_of_elliptic_genus_zero f.holomorphic e c hd hc hg hm f.surjective hb]
  split_ifs <;> simp

theorem kodaira_zero_of_two_le_of_ne_one (hχ : 2 ≤ structureEulerChar E X)
    (hk : kodairaDimension E X ≠ 1) : kodairaDimension E X = 0 := by
  obtain ⟨_,_,_⟩ := f.base_properties
  obtain ⟨e,c,hd,hc,hg⟩ := f.exists_regularFiber
  have hn := ellipticDegree_nonneg_of_two_le f.holomorphic f.surjective (by omega)
  rw [kodairaDimension_of_elliptic_genus_zero f.holomorphic e c hd hc hg hm f.surjective hb,
    ite_eq_right (not_lt.mpr hn)] at hk ⊢
  split_ifs at hk ⊢ <;> simp_all only [ne_eq,not_true_eq_false]

theorem canonicalOrder_of_euler_zero_of_kodaira_zero (hχ : structureEulerChar E X = 0)
    (hk : kodairaDimension E X = 0) :
    canonicalOrder E X = 2 ∨ canonicalOrder E X = 3 ∨
    canonicalOrder E X = 4 ∨ canonicalOrder E X = 6 := by
  obtain ⟨_,_,_⟩ := f.base_properties
  obtain ⟨e,c,hd,hc,hg⟩ := f.exists_regularFiber
  have h := (kodairaDimension_eq_zero_iff_elliptic_cases f.holomorphic e c hd hc hg hm
    f.surjective hb (f.structureEulerChar_nonneg hm)).mp hk
  simp [hχ] at h
  tauto

end ComplexGeometry.IsEllipticFibration
