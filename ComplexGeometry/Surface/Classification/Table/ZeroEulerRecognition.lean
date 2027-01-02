module

import ComplexGeometry.Surface.Classification.Table.ZeroEulerConverse
public import ComplexGeometry.LineBundle.Chern.RationalChern
public import ComplexGeometry.Surface.Classification.Table.Membership
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.Classification.Table.EulerBetti
import ComplexGeometry.Surface.Classification.Table.EulerRows
import ComplexGeometry.Surface.Classification.Table.OrderColumn
import ComplexGeometry.Surface.Classification.Table.ZeroEulerCases
import ComplexGeometry.Surface.MinimalModel.CanonicalOrder
import ComplexGeometry.Surface.MinimalModel.Invariants

/-!
# Recognition by the Euler number, rational canonical class and Kodaira dimension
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

/-- No minimality hypothesis is required. Vanishing of the rational
canonical class already excludes exceptional curves of the first kind. -/
theorem zero_euler_iff_of_classes (d : finrank ℂ E = 2)
    (hrows : ∀ M : MinimalModel E X, ∃ c, M.HasClass c) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (canonicalLine E X).rationalFirstChern = 0 ∧ eulerChar X = 0 ∧ kodairaDimension E X ≤ 0 ↔
    IsComplexTorus E X ∨ IsBiellipticSurface E X ∨ IsKodairaSurface E X ∨
      (IsClassVII E X ∧ bettiNumber X 2 = 0) := by
  refine ⟨?_,vanishing_of_zero_euler_cases d⟩
  rintro ⟨hK,he,hk⟩
  obtain ⟨c,hc⟩ := hrows (MinimalModel.of_minimal
    (isMinimalSurface_of_rationalFirstChern_eq_zero d hK))
  exact zero_euler_cases_of_hasClass d hK he hk hc

theorem MinimalModel.eulerChar_eq_steps_of_kodaira_zero_of_hasClass
    (M : MinimalModel E X) {c : SurfaceClass} (hc : M.HasClass c)
    (hk : kodairaDimension E X = 0) (hb : firstBettiNumber X ≠ 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = M.steps := by
  have hh := M.matches_of_hasClass hc
  apply M.eulerChar_eq_steps_of_bundle_classes
  cases c <;> simp [SurfaceClass.Matches,hk,hb] at hh <;> tauto

/-- With Kodaira dimension zero, vanishing of the topological Euler
characteristic already forces finite canonical order on the source. -/
theorem MinimalModel.canonicalOrder_pos_of_euler_zero_of_hasClass
    (M : MinimalModel E X) {c : SurfaceClass} (hc : M.HasClass c)
    (he : letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
      eulerChar X = 0)
    (hk : kodairaDimension E X = 0) : 0 < canonicalOrder E X := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  change eulerChar X = 0 at he
  have hb : firstBettiNumber X ≠ 0 := by
    intro hz
    have h : 2 ≤ eulerChar X := two_le_eulerChar_of_firstBettiNumber_zero M.finrank hz
    omega
  have hs : M.steps = 0 := Int.natCast_eq_zero.mp
    ((M.eulerChar_eq_steps_of_kodaira_zero_of_hasClass hc hk hb).symm.trans he)
  rw [M.canonicalOrder_eq_ite_steps,ite_eq_left hs]
  exact M.canonicalOrder_pos_of_hasClass hc hk

end ComplexGeometry
