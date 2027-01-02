module

import ComplexGeometry.Surface.Elliptic.Classification.GenusZeroKodaira
import ComplexGeometry.Surface.Classification.EllipticSurfaceClasses
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberList
import ComplexGeometry.Surface.Elliptic.Classification.GenusZeroVanishing
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound
import ComplexGeometry.Surface.Elliptic.KodairaDimension.RationalCases
import ComplexGeometry.Surface.Elliptic.KodairaDimension.DegreeZero

/-!
# The K3 branch over a rational base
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

theorem canonicalOrder_one_iff_of_genus_zero [Nontrivial B] :
    canonicalOrder E X = 1 ↔
      structureEulerChar E X = 2 ∧ multipleFiberList f.holomorphic f.surjective = [] := by
  obtain ⟨_,_,_⟩ := f.base_properties
  obtain ⟨e,c,hd,hc,hg⟩ := f.exists_regularFiber
  have h := kodairaDimension_eq_zero_iff_elliptic_cases f.holomorphic e c hd hc hg hm
    f.surjective hb (f.structureEulerChar_nonneg hm)
  constructor
  · intro hu
    have := f.compactComplexSurface.connected
    have hk := kodairaDimension_eq_zero_of_torsion E X (show 0 < (1 : ℕ) by decide)
      (by simpa only [Nat.cast_one] using (canonicalOrder_eq_one_iff E X).mp hu)
    simpa [hu] using h.mp hk
  · intro ht
    have hk := (kodairaDimension_eq_zero_iff_multipleFiberList f.holomorphic e c hd hc hg hm
      f.surjective hb (f.structureEulerChar_nonneg hm)).mpr (.inl ht)
    simpa [ht.1,ht.2] using h.mp hk

theorem k3_iff_of_genus_zero [Nontrivial B] :
    IsK3Surface E X ↔
      structureEulerChar E X = 2 ∧ multipleFiberList f.holomorphic f.surjective = [] := by
  rw [IsK3Surface,and_iff_right f.compactComplexSurface,
    f.canonicalOrder_one_iff_of_genus_zero hm hb,f.subsingleton_first_iff_of_genus_zero hb]
  exact and_iff_left_of_imp fun h ↦ by omega

theorem k3_of_two_le_of_ne_one (hχ : 2 ≤ structureEulerChar E X)
    (hk : kodairaDimension E X ≠ 1) : IsK3Surface E X ∧ structureEulerChar E X = 2 := by
  obtain ⟨_,_,_⟩ := f.base_properties
  obtain ⟨e,c,hd,hc,hg⟩ := f.exists_regularFiber
  have h := (kodairaDimension_eq_zero_iff_multipleFiberList f.holomorphic e c hd hc hg hm
    f.surjective hb (f.structureEulerChar_nonneg hm)).mp
      (f.kodaira_zero_of_two_le_of_ne_one hm hb hχ hk)
  have he := h.resolve_right (by rintro (⟨h,_⟩|⟨h,_⟩) <;> omega)
  exact ⟨(f.k3_iff_of_genus_zero hm hb).mpr he,he.1⟩

end ComplexGeometry.IsEllipticFibration
