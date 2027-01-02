module

public import ComplexGeometry.Fibration.Parameter.FiberParameter
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Sheaf.Function.HolomorphicAtlas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import ComplexGeometry.Sheaf.Fiber.Evaluation.FiberFirstValue

/-!
# The pullback of a point parameter is a local fiber equation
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

set_option backward.isDefEq.respectTransparency false in
omit [T1Space B] in
theorem pull_fiberParameter :
    pull (holomorphicFunctionsMap hp).ringMap D (fiberParameter b e) =
      ((CurveDivisor.line (CurveDivisor.point b)).pullback hp).localCoeffEquiv
        (i := b) (U := pre (TopCat.ofHom (⟨p, hp.continuous⟩ : C(M, B))) D)
        (fun _ hx ↦ e hx) (((CurveDivisor.line (CurveDivisor.point b)).pullback hp).toOpen _ (fiberDivisorSection hp b)) := by
  change (show HolomorphicFunction E (Opens.comap ⟨p, hp.continuous⟩ D) from
    pull (holomorphicFunctionsMap hp).ringMap D (fiberParameter b e)) = _
  ext x
  change (show HolomorphicFunction E (Opens.comap ⟨p, hp.continuous⟩ D) from
    (holomorphicStructureMap hp).hom.app (op D) (fiberParameter b e)) x = _
  rw [holomorphicStructureMap_app]
  change (CurveDivisor.line (CurveDivisor.point b)).localCoeffEquiv e
    ((CurveDivisor.line (CurveDivisor.point b)).toOpen D
      (CurveDivisor.canonicalSection (CurveDivisor.point b) (CurveDivisor.point_nonneg b)))
      ⟨p x.val, x.property⟩ = _
  rw [localCoeffEquiv_toOpen]
  have hr := ((CurveDivisor.line (CurveDivisor.point b)).pullback hp).localCoeffEquiv_toOpen
    (U := pre (TopCat.ofHom (⟨p, hp.continuous⟩ : C(M, B))) D)
    (i := b) (fun _ hx ↦ e hx) (fiberDivisorSection hp b) x
  exact (show (CurveDivisor.line (CurveDivisor.point b)).coeff
    (CurveDivisor.canonicalSection (CurveDivisor.point b) (CurveDivisor.point_nonneg b)).val b (p x.val) =
      ((CurveDivisor.line (CurveDivisor.point b)).pullback hp).coeff (fiberDivisorSection hp b).val b x.val from rfl).trans hr.symm

end ComplexGeometry
