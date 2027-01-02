module

import ComplexGeometry.Surface.Blowup.Pencil.RestrictionBound
import ComplexGeometry.Surface.Blowup.Pencil.IntegralFibers
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Surface.Blowup.Pencil.Resolution
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.Divisor.Equation.DivisorClosure
import ComplexGeometry.Fibration.RegularFiber.RegularFiberDivisor
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Blowup.Pencil.FiberLine
import ComplexGeometry.Surface.Blowup.Pencil.StrictFiber
import ComplexGeometry.Surface.Blowup.Transform.TransformIntersection
import ComplexGeometry.Surface.Divisor.Component.PositiveDegreeOne

/-!
# A regular member tests the square at the center
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup.PencilResolution

open Module LineCocycle

open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)
variable (hu : H.intersectionNumber (finrank_eq_two e) H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber (finrank_eq_two e) C.reducedLine)

variable (hk : (canonicalLine E M).intersectionNumber (finrank_eq_two e) H = -1)

include D hu hp hk

theorem finrank_square_le (hz : ∀ u : (H.power 2).sections, u.val a = 0) :
    finrank ℂ (H.power 2).sections ≤ finrank ℂ H.sections + 1 := by
  obtain ⟨f,b,hd,hc,hg⟩ := (D.elliptic hu hp hk).exists_regularFiber
  let T := regularFiberAtlas f D.holomorphic b hd
  let := T.chartedSpace
  let := T.isManifold
  let := isConnected_iff_connectedSpace.mp hc
  have hcl := isClosed_singleton.preimage D.holomorphic.continuous (t := {b})
  let := isCompact_iff_compactSpace.mp hcl.isCompact
  let i : ↥(D.projection ⁻¹' {b}) → M := blowdown e a ∘ Subtype.val
  have hi := (contMDiff_blowdown e a).comp T.contMDiff_val
  have hs : IsDefiningSection (fiberDivisorSection D.holomorphic b)
      (range (Subtype.val : ↥(D.projection ⁻¹' {b}) → PointBlowup e a)) := by
    rw [Subtype.range_val]
    exact isDefiningSection_fiberDivisorSection D.holomorphic b hd
  have he : (H.pullback hi).degree = 1 := by
    obtain ⟨v⟩ := D.fiberLineIso b
    have hm := intersectionNumber_eq_degreeOnCurve (finrank_eq_two e)
      (H.pullback (contMDiff_blowdown e a)) T.contMDiff_val
      hcl.isClosedEmbedding_subtypeVal.isEmbedding T.injective_mfderiv_val hs
    rw [← v.intersectionNumber_right,intersectionNumber_pullback_transformLine,
      hu,degreeOnCurve,pullback_comp] at hm
    exact hm.symm
  obtain ⟨u,_,hn,_,ha,_,_,hf⟩ := D.exists_strict_member b
  have hr : range i = {x | u.val x = 0} := by
    rw [show i = blowdown e a ∘ Subtype.val from rfl,range_comp,Subtype.range_val,
      hf,image_strictTransformSet]
    exact (zeroSet_closure_of_finite (finrank_eq_two e).ge
      ((finite_singleton a).inter_of_left _)).symm
  have hred := (reduced_irreducible_of_degree_one hp (H.dense_nonzero hn) hu).1
  rw [← hr] at hred
  exact hred.finrank_square_le_of_basePoint hi (by change T.genus ≠ 0; exact hg ▸ one_ne_zero)
    he (by change a ∈ range i; rw [hr]; exact ha) hz

end ComplexGeometry.PointBlowup.PencilResolution
