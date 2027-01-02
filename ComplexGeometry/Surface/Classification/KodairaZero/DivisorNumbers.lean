module

import ComplexGeometry.Surface.Classification.KodairaZero.PluricanonicalPart
import ComplexGeometry.Surface.Classification.KodairaZero.BettiEquality
import ComplexGeometry.Surface.Classification.KodairaZero.AdjointVanishing
import ComplexGeometry.Surface.Classification.KodairaZero.TopNumbers
import ComplexGeometry.Surface.Classification.KodairaZero.SuccessorNumbers
import ComplexGeometry.Surface.Divisor.Connected.SupportConnected
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection

/-!
# Nonempty pluricanonical divisors force two independent periods
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (hk : kodairaDimension E X = 0)
  {m : ℕ} {u : ((canonicalLine E X).power m).sections} (hu : u ≠ 0)
  (ha : algebraicDimension E X = 2) (hp : 0 < m) (hz : ∃ x, u.val x = 0)

include hm hk ha hp hu hz

/-- Keep the subdivisor and the cohomology dimension needed to test
torsion lines by restriction to this particular divisor. -/
theorem IsMinimalSurface.irregularity_of_pluricanonical_divisor_or_obstruction :
    (finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ plurigenus E X 1 = 1 ∧
      4 ≤ firstBettiNumber X ∧
      ∃ (ι : Type) (F : LineCocycle E X ι) (s : F.sections),
        s ≠ 0 ∧ DividesSection s u ∧ IsConnected {x | s.val x = 0} ∧
        finrank ℂ (moduleCohomology (divisorStructureModule s) 1) = 1) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
      finrank ℂ (J.cohomology 2) := by
  rcases firstBetti_eq_twice_irregularity_or_obstruction hm.dimension ha with hb | ho
  · rcases top_comparisons_or_line_discrepancy (E := E) (X := X) with ⟨hno,hg,ht⟩ | he
    · obtain ⟨ι,F,s,D,hd,hc,hf,ho,hgen,hdeg,he⟩ :=
        hm.exists_genus_one_part_of_kodairaDimension_zero hk hu hz
      have hs : s ≠ 0 := by
        obtain ⟨x,hx⟩ := D.dense.nonempty
        exact fun h ↦ hx (congrFun (congrArg Subtype.val h) x)
      have hT := D.successor_cohomology_of_component_degrees hm.dimension hc hgen hdeg
        (by omega) hp hu hs hno
      obtain ⟨hq,hp'⟩ := hm.irregularity_of_successor_adjoint hs hu hd hk ha hb.ge hg hf ho hT
      refine .inl ⟨hq,hp',?_,ι,F,s,hs,hd,hc.isConnected D hm.dimension,he⟩
      rw [hb,hq]
      norm_num
    exact .inr (.inr he)
  exact .inr (.inl ho)

end ComplexGeometry
