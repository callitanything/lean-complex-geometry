module

import ComplexGeometry.Divisor.Hypersurface.Cohomology
import ComplexGeometry.Curve.Canonical.CurveCanonicalDegree
import ComplexGeometry.LineBundle.Section.Differential.Normal
import ComplexGeometry.Manifold.Embedding.EmbeddedDifferential
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.Sheaf.Cohomology.Basic
import ComplexGeometry.Manifold.Embedding.SliceAtlas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup

/-!
# Global adjoint sections on a smooth connected compact divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S : Set X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}

open LineCocycle

namespace LineCocycle

variable [T2Space X] (d : finrank ℂ E = 2)

include d in
theorem IsDefiningSection.finrank_adjoint (hs : IsDefiningSection s S)
    (hk : IsCompact S) (hc : IsConnected S) :
    finrank ℂ (moduleCohomology (divisorModule s ((canonicalLine E X).tensor L)) 0) =
    finrank ℂ (moduleCohomology (divisorStructureModule s) 1) := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
  have h := hs.isSmoothHypersurface e
  let a := h.embeddedAtlas
  let := a.chartedSpace
  let := a.isManifold
  let := isCompact_iff_compactSpace.mp hk
  let := isConnected_iff_connectedSpace.mp hc
  have ht : IsDefiningSection s (range (Subtype.val : S → X)) := by
    rw [Subtype.range_coe]
    exact hs
  let i := a.contMDiff_val
  have he := h.closed.isClosedEmbedding_subtypeVal
  have hd := a.injective_mfderiv_val
  have hz : ∀ x : S, s.val x.val = 0 := fun x ↦ (hs.zero_iff _).mpr x.property
  let u := adjunctionOfSection s i hz e hd (fun x ↦ hs.transverse _ (hz x))
  rw [(ht.divisorCohomologyEquiv _ i he hd 0).finrank_eq,(cohomologyZero _).finrank_eq,
    (u.sectionsEquiv.restrictScalars ℂ).finrank_eq,finrank_canonicalLine]
  exact (ht.divisorCohomologyEquiv (LineCocycle.trivial E X) i he hd 1).finrank_eq.symm

end LineCocycle

end ComplexGeometry
