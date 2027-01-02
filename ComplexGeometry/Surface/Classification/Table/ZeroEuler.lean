module

import ComplexGeometry.Surface.Classification.Table.EulerMinimality
import ComplexGeometry.Surface.Classification.EnriquesKodaira
public import ComplexGeometry.Topology.Betti.Euler
public import ComplexGeometry.LineBundle.Chern.RationalChern
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Kodaira.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Surface.Classification.Table.ZeroEulerDimension
import ComplexGeometry.Surface.Classification.Table.ZeroEulerRecognition
import ComplexGeometry.Surface.MinimalModel.Existence
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Vanishing of the topological Euler characteristic in nonpositive Kodaira dimension
-/

public noncomputable section

open TauCeti Module
open scoped ContDiff Manifold

namespace ComplexGeometry

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- On a compact connected Hausdorff complex surface, the three numerical conditions characterize
exactly the displayed classes of surfaces. -/
theorem zero_euler_iff (d : finrank ℂ E = 2) :
    (canonicalLine E X).rationalFirstChern = 0 ∧ topologicalEulerChar X = 0 ∧
      kodairaDimension E X ≤ 0 ↔
    IsComplexTorus E X ∨ IsBiellipticSurface E X ∨ IsKodairaSurface E X ∨
      (IsClassVII E X ∧ bettiNumber X 2 = 0) := by
  let : FiniteCWType X := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  rw [topologicalEulerChar_eq_eulerChar]
  exact zero_euler_iff_of_classes d MinimalModel.exists_hasClass

/-- On a compact connected Hausdorff complex surface, Euler characteristic zero and Kodaira
dimension zero characterize the displayed torus, bi-elliptic, and Kodaira cases. -/
theorem zero_euler_kodaira_zero_iff (d : finrank ℂ E = 2) :
    topologicalEulerChar X = 0 ∧ kodairaDimension E X = 0 ↔
      IsComplexTorus E X ∨ IsBiellipticSurface E X ∨ IsKodairaSurface E X := by
  let : FiniteCWType X := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  rw [topologicalEulerChar_eq_eulerChar]
  exact zero_euler_kodaira_zero_iff_of_classes d MinimalModel.exists_hasClass

/-- On a compact connected Hausdorff complex surface, the displayed vanishing conditions and
Kodaira dimension `⊥` characterize class VII with second Betti number zero. -/
theorem zero_euler_kodaira_bot_iff (d : finrank ℂ E = 2) :
    (canonicalLine E X).rationalFirstChern = 0 ∧ topologicalEulerChar X = 0 ∧
      kodairaDimension E X = ⊥ ↔ IsClassVII E X ∧ bettiNumber X 2 = 0 := by
  let : FiniteCWType X := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  rw [topologicalEulerChar_eq_eulerChar]
  exact zero_euler_kodaira_bot_iff_of_classes d MinimalModel.exists_hasClass

omit [FiniteDimensional ℂ E] in
/-- On a compact connected Hausdorff complex surface of Kodaira dimension zero, Euler characteristic
zero is equivalent to minimality and nonzero first Betti number. -/
theorem eulerChar_zero_iff_of_kodaira_zero (d : finrank ℂ E = 2)
    (hk : kodairaDimension E X = 0) :
    topologicalEulerChar X = 0 ↔ IsMinimalSurface E X ∧ firstBettiNumber X ≠ 0 := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by rw [d]; decide)
  let : FiniteCWType X := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  rw [topologicalEulerChar_eq_eulerChar]
  obtain ⟨M⟩ := nonempty_minimalModel (X := X) d
  obtain ⟨_,hc⟩ := M.exists_hasClass
  exact M.eulerChar_zero_iff_of_kodaira_zero_of_hasClass hc hk

end ComplexGeometry
