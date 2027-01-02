module

import ComplexGeometry.Surface.EllipticBundle.Order
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod
import ComplexGeometry.Surface.Classification.KodairaZero.Recognition
import ComplexGeometry.Torus.FirstBetti

/-!
# The four pairs of irregularity and geometric genus
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (d : finrank ℂ E = 2) (h : IsK3Surface E X ∨ IsEnriquesSurface E X ∨ IsBiellipticSurface E X ∨ IsComplexTorus E X)
  (hb : firstBettiNumber X = ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞))

include h

theorem plurigenus_one_of_k3_enriques_bielliptic_or_torus :
    plurigenus E X 1 = if canonicalOrder E X = 1 then 1 else 0 := by
  have ht := canonicalOrder_pos_of_k3_enriques_bielliptic_or_torus h
  have hd := (mem_trivialDegrees_iff_order_dvd E X (canonicalOrder E X)).mpr (dvd_refl _)
  rw [plurigenus_of_kodairaDimension_le_zero E X
    (kodairaDimension_eq_zero_of_torsion E X ht hd).le,
    firstPluricanonicalDegree_eq_order_of_torsion E X ht hd]
  simp only [Nat.dvd_one]

include d hb

theorem hodge_cases_of_k3_enriques_bielliptic_or_torus :
    ((IsK3Surface E X ∧ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 1) ∨
      (IsEnriquesSurface E X ∧ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 0) ∨
      (IsBiellipticSurface E X ∧ finrank ℂ (holomorphicCohomology E X 1) = 1 ∧ plurigenus E X 1 = 0) ∨
      (IsComplexTorus E X ∧ finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ plurigenus E X 1 = 1)) := by
  have hp := plurigenus_one_of_k3_enriques_bielliptic_or_torus h
  have hq := congrArg ENat.toNat hb
  simp only [ENat.toNat_natCast] at hq
  rcases h with h | h | h | h
  · rw [h.firstBettiNumber_eq_zero, ENat.toNat_zero] at hq
    exact .inl ⟨h,by omega,by simpa [h.2.1] using hp⟩
  · rw [h.2.1, ENat.toNat_zero] at hq
    exact .inr (.inl ⟨h,by omega,by simpa [h.2.2] using hp⟩)
  · have hn : canonicalOrder E X ≠ 1 := by have := h.canonicalOrder_cases; omega
    rw [h.2.1] at hq
    norm_num at hq
    exact .inr (.inr (.inl ⟨h,by omega,by simpa [hn] using hp⟩))
  rw [h.firstBettiNumber_surface d] at hq
  change 4 = 2 * finrank ℂ (holomorphicCohomology E X 1) at hq
  exact .inr (.inr (.inr ⟨h,by omega,by simpa [h.canonicalOrder_eq_one] using hp⟩))

end ComplexGeometry
