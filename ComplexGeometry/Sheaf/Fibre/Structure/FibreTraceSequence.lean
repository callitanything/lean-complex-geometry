module

public import ComplexGeometry.Divisor.Structure.LocalDivisorSequence
public import ComplexGeometry.Fibration.Parameter.PullFibreParameter
public import ComplexGeometry.Sheaf.Fibre.Structure.InverseFibreScalar

/-!
# The exact local parameter sequence on a fibre with multiplicities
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
theorem shortExact_fibreTrace :
    ∃ hz : inverseFibreScalar (holomorphicFunctionsMap hp).ringMap
        (M := SheafOfModules.unit (holomorphicStructureSheaf E M)) b hb (fibreParameter b e) ≫
      BaseMap.adjoint (Trace.incl (X := TopCat.of M) (p ⁻¹' {b}))
        (divisorRestrictionMap (fibreDivisorSection hp b) (p ⁻¹' {b})) = 0, (ShortComplex.mk _ _ hz).ShortExact := by
  have hZ : p ⁻¹' {b} ⊆ (pre (TopCat.ofHom (⟨p, hp.continuous⟩ : C(M, B))) D : Set M) := by
    intro x hx
    change p x ∈ D
    simpa only [mem_preimage, mem_singleton_iff] using (show p x ∈ D from (show p x = b from hx).symm ▸ hb)
  have h := shortExact_localDivisorSequence (fibreDivisorSection hp b)
    (fun _ hx ↦ e hx) (p ⁻¹' {b}) hZ (dense_fibreDivisorSection hp b hn)
  change ∃ hz : localScalarAlong (Trace.incl (X := TopCat.of M) (p ⁻¹' {b})) (Trace.top_le_tr hZ)
      (pull (holomorphicFunctionsMap hp).ringMap D (fibreParameter b e))
      (SheafOfModules.unit (holomorphicStructureSheaf E M)) ≫
    BaseMap.adjoint (Trace.incl (X := TopCat.of M) (p ⁻¹' {b}))
      (divisorRestrictionMap (fibreDivisorSection hp b) (p ⁻¹' {b})) = 0,
      (ShortComplex.mk _ _ hz).ShortExact
  rw [pull_fibreParameter]
  exact h

end ComplexGeometry
