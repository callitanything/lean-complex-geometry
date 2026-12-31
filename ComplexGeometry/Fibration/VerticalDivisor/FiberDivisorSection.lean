module

public import ComplexGeometry.LineBundle.Pullback.Basic
public import ComplexGeometry.Curve.Point.Divisor
public import ComplexGeometry.LineBundle.Section.Identity

/-!
# The Cartier divisor of a fiber of a map to a curve
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T1Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)

/-- The equation of the fiber is pulled back before taking its zero set. -/
def fiberDivisorSection : ((CurveDivisor.line (CurveDivisor.point b)).pullback hp).sections :=
  (CurveDivisor.line (CurveDivisor.point b)).pullbackSections hp
    (CurveDivisor.canonicalSection (CurveDivisor.point b) (CurveDivisor.point_nonneg b))

theorem fiberDivisorSection_zero_iff (x : M) :
    (fiberDivisorSection hp b).val x = 0 ↔ p x = b := by
  change ((CurveDivisor.line (CurveDivisor.point b)).pullbackSections hp
    (CurveDivisor.canonicalSection (CurveDivisor.point b) (CurveDivisor.point_nonneg b))).val x = 0 ↔ _
  rw [LineCocycle.pullbackSections_apply]
  constructor
  · intro hx
    by_contra hn
    exact (CurveDivisor.isPointSection b).away (p x) hn hx
  · intro hx
    rw [hx]
    exact (CurveDivisor.isPointSection b).at_point

theorem fiberDivisorSection_zero :
    ∀ x ∈ p ⁻¹' {b}, (fiberDivisorSection hp b).val x = 0 := by
  intro x hx
  exact (fiberDivisorSection_zero_iff hp b x).2 hx

theorem dense_fiberDivisorSection [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [PreconnectedSpace M] (h : ∃ x, p x ≠ b) :
    Dense {x | (fiberDivisorSection hp b).val x ≠ 0} := by
  apply ((CurveDivisor.line (CurveDivisor.point b)).pullback hp).dense_nonzero
  obtain ⟨x, hx⟩ := h
  intro hs
  have hv := congrFun (congrArg Subtype.val hs) x
  exact hx ((fiberDivisorSection_zero_iff hp b x).1 hv)

end ComplexGeometry
