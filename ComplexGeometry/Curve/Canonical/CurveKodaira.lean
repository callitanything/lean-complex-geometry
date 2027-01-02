module

public import ComplexGeometry.Curve.Canonical.CurvePlurigenus
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
public import ComplexGeometry.Fibration.Evaluation.Ratio.RatioDivisor
public import ComplexGeometry.LineBundle.Canonical.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.Sheaves.Init
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedImage
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import ComplexGeometry.Fibration.Evaluation.Rounding.ZeroRoundingLoss

/-!
# Kodaira dimension zero over a compact curve in the torsion case
-/

public section

open CategoryTheory Opposite Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CurveDivisor

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u : L.sections}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  [T1Space B] {q : B → ℚ} (h : ∀ b, HasFiberRatioAt hp u b (q b))
  {ν : Type*} (A : LineCocycle ℂ B ν)
  (hK : (canonicalLine E M).picardClass = (A.pullback hp).picardClass * L.picardClass)
  [CompactSpace B] [T2Space M] [ConnectedSpace M]

include hconn hK in
theorem kodairaDimension_of_torsion_clearedLine
    (ht : (clearedLine A (ratioDivisor ho hpr.isClosedMap hs h)).IsTorsion) :
    kodairaDimension E M = 0 := by
  let _ : CompactSpace M := ⟨by simpa using hpr.isCompact_preimage isCompact_univ⟩
  let _ : ConnectedSpace B := hs.connectedSpace hp.continuous
  apply (kodairaDimension_eq_zero_iff E M).mpr
  constructor
  · intro m hm
    rw [plurigenus_of_torsion_clearedLine hp ho hs hpr hconn h A hK ht m]
    split <;> omega
  · exact exists_positive_plurigenus_of_torsion_clearedLine hp ho hs hpr hconn h A hK ht

end ComplexGeometry.LineCocycle
