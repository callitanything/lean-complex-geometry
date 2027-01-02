module

import ComplexGeometry.Curve.Degree.CurvePullbackDegree
import ComplexGeometry.LineBundle.Tensor.Local
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Sheaf.Cohomology.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Divisor.Hypersurface.Cohomology
import ComplexGeometry.Fibration.RegularFiber.Basic
import ComplexGeometry.Fibration.RegularFiber.RegularFiberDivisor
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup

/-!
# Twists from the base on one regular fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (b : B) (e : E ≃ₗ[ℂ] ℂ × ℂ) (hr : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  {ι ν : Type*} (L : LineCocycle E X ι) (A : LineCocycle ℂ B ν)

include e hr in
theorem finrank_divisorModule_twist_regular (i : ℕ) :
    finrank ℂ (moduleCohomology (divisorModule (fiberDivisorSection hp b)
      ((A.pullback hp).tensor L)) i) =
    finrank ℂ (moduleCohomology (divisorModule (fiberDivisorSection hp b) L) i) := by
  let T := regularFiberAtlas e hp b hr
  let := T.chartedSpace
  let := T.isManifold
  have he := (isClosed_singleton.preimage hp.continuous (t := {b})).isClosedEmbedding_subtypeVal
  have hd : IsDefiningSection (fiberDivisorSection hp b)
      (range (Subtype.val : ↥(p ⁻¹' {b}) → X)) := by
    rw [Subtype.range_val]
    exact isDefiningSection_fiberDivisorSection hp b hr
  have ht : ((A.pullback hp).pullback T.contMDiff_val).IsTrivial := by
    rw [pullback_comp]
    exact isTrivial_pullback_of_constant A _ (y := b) (fun x ↦ x.property)
  obtain ⟨g⟩ := (isTrivial_iff_iso _).mp ht
  rw [(hd.divisorCohomologyEquiv _ T.contMDiff_val he T.injective_mfderiv_val i).finrank_eq,
    (hd.divisorCohomologyEquiv L T.contMDiff_val he T.injective_mfderiv_val i).finrank_eq,
    pullback_tensor]
  let N := L.pullback T.contMDiff_val
  exact (moduleCohomologyEquiv i ((g.symm.tensor (Iso.refl N)).trans N.trivialTensor).moduleIso).finrank_eq

end ComplexGeometry.LineCocycle
