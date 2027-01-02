module

import ComplexGeometry.Surface.Classification.Table.ZeroEulerRecognition
import ComplexGeometry.Surface.MinimalModel.Existence
public import ComplexGeometry.LineBundle.Chern.RationalChern
public import ComplexGeometry.Surface.Classification.Table.Membership
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.Classification.ClassDimensions
import ComplexGeometry.Surface.Classification.Table.EulerBetti
import ComplexGeometry.Surface.EllipticBundle.Euler
import ComplexGeometry.Surface.Kodaira.Order
import ComplexGeometry.Surface.MinimalModel.Torsion
import ComplexGeometry.Surface.TorusCover.Euler

/-!
# Separate vanishing criteria in Kodaira dimensions zero and minus infinity
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti Module

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- Finite canonical order on the original surface follows from the
two numerical equalities on the left. -/
theorem zero_euler_kodaira_zero_iff_of_classes (d : finrank ℂ E = 2)
    (hrows : ∀ M : MinimalModel E X, ∃ c, M.HasClass c) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 ∧ kodairaDimension E X = 0 ↔
      IsComplexTorus E X ∨ IsBiellipticSurface E X ∨ IsKodairaSurface E X := by
  constructor
  · rintro ⟨he,hk⟩
    obtain ⟨M⟩ := nonempty_minimalModel (X := X) d
    obtain ⟨c,hc⟩ := hrows M
    have hn := M.canonicalOrder_pos_of_euler_zero_of_hasClass hc he hk
    have h := (zero_euler_iff_of_classes d hrows).mp
      ⟨rationalFirstChern_eq_zero_of_canonicalOrder_pos hn,he,hk.le⟩
    rcases h with ht|hb|hc|⟨hv,_⟩
    · exact .inl ht
    · exact .inr (.inl hb)
    · exact .inr (.inr hc)
    · have hb := hv.2.1
      simp [hk] at hb
  · rintro (ht|hb|hc)
    · exact ⟨ht.eulerChar_eq_zero d,ht.kodairaDimension_eq_zero⟩
    · exact ⟨hb.eulerChar_eq_zero,hb.kodairaDimension_eq_zero⟩
    · exact ⟨hc.eulerChar_eq_zero,hc.kodairaDimension_eq_zero⟩

theorem zero_euler_kodaira_bot_iff_of_classes (d : finrank ℂ E = 2)
    (hrows : ∀ M : MinimalModel E X, ∃ c, M.HasClass c) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (canonicalLine E X).rationalFirstChern = 0 ∧ eulerChar X = 0 ∧ kodairaDimension E X = ⊥ ↔
      IsClassVII E X ∧ bettiNumber X 2 = 0 := by
  constructor
  · rintro ⟨hK,he,hk⟩
    have h := (zero_euler_iff_of_classes d hrows).mp ⟨hK,he,hk.le.trans bot_le⟩
    rcases h with ht|hb|hc|hv
    · simp [ht.kodairaDimension_eq_zero] at hk
    · simp [hb.kodairaDimension_eq_zero] at hk
    · simp [hc.kodairaDimension_eq_zero] at hk
    · exact hv
  · rintro ⟨hv,h₂⟩
    let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    exact ⟨(canonicalLine E X).rationalFirstChern_eq_zero_of_bettiNumber_eq_zero h₂,
      (topologicalEulerChar_eq_eulerChar X).symm.trans (hv.eulerChar_eq_zero_iff.mpr h₂),
      hv.2.1⟩

end ComplexGeometry
