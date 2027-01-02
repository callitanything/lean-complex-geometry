module

public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Chern.RationalChern
public import ComplexGeometry.Surface.Kodaira.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.Classification.ClassDimensions
import ComplexGeometry.Surface.Classification.Table.EulerBetti
import ComplexGeometry.Surface.EllipticBundle.Euler
import ComplexGeometry.Surface.EllipticBundle.Order
import ComplexGeometry.Surface.Kodaira.Order
import ComplexGeometry.Surface.MinimalModel.Torsion
import ComplexGeometry.Surface.TorusCover.Euler

/-!
# The Euler and canonical vanishing tests on the four remaining types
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

/-- This implication only uses the geometric hypotheses on the individual
classes. In class VII we use the second Betti number instead of torsion
of the canonical bundle. -/
theorem vanishing_of_zero_euler_cases (d : finrank ℂ E = 2)
    (h : IsComplexTorus E X ∨ IsBiellipticSurface E X ∨ IsKodairaSurface E X ∨
      (IsClassVII E X ∧ bettiNumber X 2 = 0)) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (canonicalLine E X).rationalFirstChern = 0 ∧ eulerChar X = 0 ∧ kodairaDimension E X ≤ 0 := by
  rcases h with ht|hb|hk|⟨hv,h₂⟩
  · exact ⟨rationalFirstChern_eq_zero_of_canonicalOrder_pos (by rw [ht.canonicalOrder_eq_one]; decide),
      ht.eulerChar_eq_zero d,ht.kodairaDimension_eq_zero.le⟩
  · exact ⟨rationalFirstChern_eq_zero_of_canonicalOrder_pos (by have := hb.canonicalOrder_cases; omega),
      hb.eulerChar_eq_zero,hb.kodairaDimension_eq_zero.le⟩
  · have hn : 0 < canonicalOrder E X := by
      rcases hk with hp|hs
      · rw [hp.canonicalOrder_eq_one]
        decide
      · exact hs.canonicalOrder_pos
    exact ⟨rationalFirstChern_eq_zero_of_canonicalOrder_pos hn,
      hk.eulerChar_eq_zero,hk.kodairaDimension_eq_zero.le⟩
  · let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    exact ⟨(canonicalLine E X).rationalFirstChern_eq_zero_of_bettiNumber_eq_zero h₂,
      (topologicalEulerChar_eq_eulerChar X).symm.trans (hv.eulerChar_eq_zero_iff.mpr h₂),
      hv.2.1.le.trans bot_le⟩

end ComplexGeometry
