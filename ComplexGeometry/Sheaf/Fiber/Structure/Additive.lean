module

public import ComplexGeometry.Divisor.Restriction.Cohomology
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection

/-!
# The additive structure sheaf of a fiber with its multiplicities
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open LineCocycle

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T1Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)

/-- The inverse image on the actual fiber of the quotient by the
pulled-back point equation. No reduction is taken. -/
abbrev fiberAdditiveSheaf : AbSheaf (TopCat.of ↥(p ⁻¹' {b})) :=
  divisorFunctions (fiberDivisorSection hp b) (p ⁻¹' {b})

abbrev holomorphicFiberRestriction (q : ℕ) :
    holomorphicCohomology E M q →+ Hs (fiberAdditiveSheaf hp b) q :=
  divisorRestriction (fiberDivisorSection hp b) (p ⁻¹' {b}) q

abbrev constantToFiber {P : Type} [AddCommGroup P] (c : P →+ ℂ) :
    GX (TopCat.of ↥(p ⁻¹' {b})) P ⟶ fiberAdditiveSheaf hp b :=
  constantToDivisor (fiberDivisorSection hp b) (p ⁻¹' {b}) c

omit [T1Space B] in
theorem holomorphicFiberRestriction_ne_zero
    [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [PreconnectedSpace M]
    (hn : ∃ x, p x ≠ b) (q : ℕ) (x : holomorphicCohomology E M q)
    (hx : holomorphicRestriction E (p ⁻¹' {b}) q x ≠ 0) :
    holomorphicFiberRestriction hp b q x ≠ 0 := by
  exact divisorRestriction_ne_zero (fiberDivisorSection hp b) (p ⁻¹' {b})
    (dense_fiberDivisorSection hp b hn) (fiberDivisorSection_zero hp b) q x hx

end ComplexGeometry
