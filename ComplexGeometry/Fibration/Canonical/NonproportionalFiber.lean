module

import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedPullback
import ComplexGeometry.LineBundle.Chern.TorsionHomology
import ComplexGeometry.LineBundle.Section.Compact
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.Evaluation.Ratio.ClearedLine
public import ComplexGeometry.Fibration.Evaluation.Ratio.RatioDivisor
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology

/-!
# A vanishing first plurigenus forces nonproportionality

The homology hypothesis is integral. Vanishing of its rank alone
would not exclude a nontrivial torsion line.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CurveDivisor

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u : L.sections}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  [T1Space B] {q : B → ℚ} (ho : IsOpenMap p) (hc : IsClosedMap p) (hs : Surjective p)
  (h : ∀ b, HasFiberRatioAt hp u b (q b))
  {ν : Type*} (A : LineCocycle ℂ B ν)
  (hK : (canonicalLine E M).picardClass = (A.pullback hp).picardClass * L.picardClass)
  [CompactSpace B] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Subsingleton (FirstHomology M)]

include hK in
theorem exists_nonproportional_of_plurigenus_one_eq_zero
    (ht : (clearedLine A (ratioDivisor ho hc hs h)).IsTorsion)
    (hz : plurigenus E M 1 = 0) :
    ∃ b, ¬ HasProportionalFiberAt hp u b (q b) := by
  classical
  by_contra hn
  have hv : ∀ b, HasProportionalFiberAt hp u b (q b) := by
    simpa using hn
  have ht' := isTorsion_canonical_of_clearedLine ho hc hs h A hK ht hv
  have hf := IsTrivial.finrank_eq_one ht'.isTrivial_of_subsingleton_firstHomology
  have hp' : plurigenus E M 1 = 1 := by
    change Module.finrank ℂ (canonicalPower E M (1 : ℤ)) = 1
    rw [← canonicalLine_sections, (canonicalLine E M).power_one]
    exact hf
  rw [hz] at hp'
  exact Nat.zero_ne_one hp'

end ComplexGeometry.LineCocycle
