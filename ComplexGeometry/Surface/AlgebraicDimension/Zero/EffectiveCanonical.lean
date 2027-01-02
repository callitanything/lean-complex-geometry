module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.TorsionObstruction
import ComplexGeometry.Surface.AlgebraicDimension.Zero.GenusOnePart
public import ComplexGeometry.LineBundle.Chern.Basic
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Topology.Betti.Basic

/-!
# A nonempty canonical divisor forces a higher cohomology obstruction
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsMinimalSurface

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

/-- The divisor argument only needs a single part of the canonical
divisor. The possible exceptions are a discrepancy with duality in the
top degree and higher cohomology of an order-two line. -/
theorem canonical_trivial_or_higher_obstruction
    (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0)
    (hb : 3 ≤ firstBettiNumber X) (hχ : 0 ≤ structureEulerChar E X)
    (hg : 0 < finrank ℂ (canonicalLine E X).sections) :
    (canonicalLine E X).IsTrivial ∨
    (∃ (μ : Type) (B : LineCocycle E X μ), Subsingleton (B.Hom (canonicalLine E X)) ∧
      0 < finrank ℂ (B.cohomology 2)) ∨
    ∃ A : LineCocycle E X X, A.firstChern = 0 ∧ orderOf A.picardClass = 2 ∧
      ∃ q, 3 ≤ q ∧ Nontrivial (A.cohomology q) := by
  let := nontrivial_of_finrank_pos hg
  obtain ⟨u,hu⟩ := exists_ne (0 : (canonicalLine E X).sections)
  by_cases ht : (canonicalLine E X).IsTrivial
  · exact .inl ht
  right
  have hz : ∃ w : ((canonicalLine E X).power 1).sections, w ≠ 0 ∧ ∃ x, w.val x = 0 := by
    rw [power_one]
    refine ⟨u,hu,?_⟩
    by_contra! hk
    exact ht ⟨u,hk⟩
  obtain ⟨w,hw,hw'⟩ := hz
  obtain ⟨_,F,s,D,_,_,_,hc,_,_,hd⟩ :=
    hm.exists_genus_one_part ha (m := 1) zero_lt_one hw hw'
  obtain ⟨x,hx⟩ := D.dense.nonempty
  have hs : s ≠ 0 := fun h ↦ hx (congrFun (congrArg Subtype.val h) x)
  exact exists_higher_obstruction ha hb hs hc.isPreconnected hd hχ hu

end ComplexGeometry.IsMinimalSurface
