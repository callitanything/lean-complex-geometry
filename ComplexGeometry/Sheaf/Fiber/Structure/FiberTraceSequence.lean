module

import ComplexGeometry.Divisor.Structure.LocalDivisorSequence
import ComplexGeometry.Fibration.Parameter.PullFiberParameter
public import ComplexGeometry.Sheaf.Fiber.Structure.InverseFiberScalar
public import ComplexGeometry.Divisor.Structure.DivisorFunctions
public import ComplexGeometry.Fibration.Parameter.FiberParameter
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Sheaf.Function.HolomorphicAtlas

/-!
# The exact local parameter sequence on a fiber with multiplicities
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold
open Oka Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert

namespace ComplexGeometry

open DirectImage LineCocycle

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T1Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (b : B)
  {D : Opens B} (hb : b ∈ D)
  (e : D ≤ (CurveDivisor.line (CurveDivisor.point b)).domain b)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [PreconnectedSpace M]
  (hn : ∃ x, p x ≠ b)

include hn in
set_option backward.isDefEq.respectTransparency false in
omit [T1Space B] in
theorem shortExact_fiberTrace :
    ∃ hz : inverseFiberScalar (holomorphicFunctionsMap hp).ringMap
        (M := SheafOfModules.unit (holomorphicStructureSheaf E M)) b hb (fiberParameter b e) ≫
      BaseMap.adjoint (Trace.incl (X := TopCat.of M) (p ⁻¹' {b}))
        (divisorRestrictionMap (fiberDivisorSection hp b) (p ⁻¹' {b})) = 0, (ShortComplex.mk _ _ hz).ShortExact := by
  have hZ : p ⁻¹' {b} ⊆ (pre (TopCat.ofHom (⟨p, hp.continuous⟩ : C(M, B))) D : Set M) := by
    intro x hx
    change p x ∈ D
    simpa only [mem_preimage, mem_singleton_iff] using (show p x ∈ D from (show p x = b from hx).symm ▸ hb)
  have h := shortExact_localDivisorSequence (fiberDivisorSection hp b)
    (fun _ hx ↦ e hx) (p ⁻¹' {b}) hZ (dense_fiberDivisorSection hp b hn)
  change ∃ hz : localScalarAlong (Trace.incl (X := TopCat.of M) (p ⁻¹' {b})) (Trace.top_le_tr hZ)
      (pull (holomorphicFunctionsMap hp).ringMap D (fiberParameter b e))
      (SheafOfModules.unit (holomorphicStructureSheaf E M)) ≫
    BaseMap.adjoint (Trace.incl (X := TopCat.of M) (p ⁻¹' {b}))
      (divisorRestrictionMap (fiberDivisorSection hp b) (p ⁻¹' {b})) = 0,
      (ShortComplex.mk _ _ hz).ShortExact
  rw [pull_fiberParameter]
  exact h

end ComplexGeometry
