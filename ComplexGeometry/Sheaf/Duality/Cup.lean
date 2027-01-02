module

import ComplexGeometry.Sheaf.Duality.Evaluation
public import ComplexGeometry.Sheaf.Duality.Trace
import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Cup
public import ComplexGeometry.Sheaf.Cohomology.Cup.Basic
public import ComplexGeometry.Sheaf.Module.Hom.Evaluation

/-!
# The duality pairing as a cup product

The pairing of Serre duality is the cup product `H^q(N) × H^l(K ⊗ N^∨) → H^n(N ⊗ (K ⊗ N^∨))`,
followed by the evaluation with values in `K` and the trace by integration. The
class of `N` is on the left everywhere and no sign occurs. This order of the two
forms agrees with Demailly VI (7.3) and Huybrechts §4.1.
The manifold lies in `Type` as required by the sheaf cohomology construction.
-/

public noncomputable section

open TopologicalSpace IsManifold CategoryTheory
open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open ComplexGeometry ComplexGeometry.ANNSComparison HolomorphicModule

namespace ComplexGeometry.SerreDuality

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [CompactSpace M] {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M)) {r : ℕ} (hf : HasLocalFrames N r)

/-- On a compact Hausdorff complex manifold, evaluation of the cup product of classes of
closed forms is the class of their wedge product. Local frames supply tensor exactness. -/
theorem dualEvaluation_cup {q l : ℕ} (h : q + l = n)
    (v : closedDolbeaultForms (framedBundle E M e N hf).data 0 q)
    (w : closedDolbeaultForms (Dual.bundle (framedBundle E M e N hf).data).data n l) :
    moduleCohomologyMap n (dualEvaluation N (canonicalLine E M).moduleSheaf)
      (@moduleCup E _ _ M _ _ N _ q l n hf.isTensorExact h (dolbeaultEquiv E M e N hf q (dolbeaultClass v))
        (dualDolbeaultEquiv E M e N hf l (dolbeaultClass w))) =
      canonicalDolbeaultEquiv E M e n (dolbeaultClass (FormSheaf.wedgeCycle
        (Partners.evaluation (framedBundle E M e N hf).data) v w h)) :=
  by
    let := hf.isTensorExact
    exact FormSheaf.encodedEquiv_cup (Partners.evaluation (framedBundle E M e N hf).data) _ _ _ _ _ _ _
      (dualEvaluation_reading E M e N hf) v w h

/-- The pairing of Serre duality is the cup product, followed by the evaluation and
the trace on a compact Hausdorff complex manifold. Local frames supply tensor exactness. -/
theorem serrePairing_eq_cup {q l : ℕ} (h : q + l = n) (x : moduleCohomology N q)
    (y : moduleCohomology (dualCoefficients E M N) l) :
    serrePairing E M e N hf h x y = canonicalTrace E M e
      (moduleCohomologyMap n (dualEvaluation N (canonicalLine E M).moduleSheaf)
        (@moduleCup E _ _ M _ _ N _ q l n hf.isTensorExact h x y)) := by
  let := hf.isTensorExact
  obtain ⟨x',rfl⟩ := (dolbeaultEquiv E M e N hf q).surjective x
  obtain ⟨y',rfl⟩ := (dualDolbeaultEquiv E M e N hf l).surjective y
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x'
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ y'
  exact (serrePairing_eq_trace E M e N hf h v w).trans
    (congrArg (canonicalTrace E M e) (dualEvaluation_cup E M e N hf h v w)).symm

end ComplexGeometry.SerreDuality
