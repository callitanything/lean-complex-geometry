module

import ComplexGeometry.Surface.AlgebraicDimension.Zero.CanonicalAlternative
import ComplexGeometry.Surface.Intersection.NegativePower
public import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
import ComplexGeometry.Divisor.LineBundle.PowerTrivialization
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Surface.AlgebraicDimension.Zero.SuccessorTwist
import ComplexGeometry.Surface.Divisor.Cohomology.AdjointRestriction
import ComplexGeometry.LineBundle.Twist.Basic

/-!
# Restriction of the adjoint powers and the top-degree comparison
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module CategoryTheory LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections}
  (d : finrank ℂ E = 2) (D : IsCompactDivisor s)
  (hc : D.IsNumericallyConnected d) (hg : arithmeticGenus s = 1)
  (hd : ∀ i, (D.componentDivisor i).degree d ((canonicalLine E X).tensor F) = 0)
  (hk : 0 < finrank ℂ ((canonicalLine E X).cohomology 2))

include hc hg hd hk

omit [ConnectedSpace X] in
theorem LineCocycle.IsCompactDivisor.trivial_adjoint_power_of_vanishing
    (hz : Subsingleton (((canonicalLine E X).tensor F).cohomology 2)) (n : ℕ) :
    Nonempty (divisorStructureModule s ≅
      divisorModule s (((canonicalLine E X).tensor F).power n)) := by
  apply trivial_divisorModule_power
  apply D.trivial_of_drop_two d _ hc hg hd
  have he : (F.homLine ((canonicalLine E X).tensor F)).picardClass =
      (canonicalLine E X).picardClass := by
    simp [homLine,picardClass_tensor,picardClass_dual,mul_comm]
  obtain ⟨e⟩ := (picardClass_eq_iff _ _).mp he
  rw [(moduleCohomologyEquiv 2 e.moduleIso).finrank_eq, finrank_zero_of_subsingleton]
  exact hk

theorem LineCocycle.IsCompactDivisor.successor_cohomology_of_component_degrees
    {m : ℕ} (hp : 0 < m) {u : ((canonicalLine E X).power m).sections} (hu : u ≠ 0)
    (hs : s ≠ 0) (hno : ¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) :
    let T := ((canonicalLine E X).tensor F).power (↑(m + 1 : ℕ))
    0 < finrank ℂ (T.cohomology 1) ∧ Subsingleton (T.cohomology 2) := by
  let K := canonicalLine E X
  have hz : Subsingleton ((K.tensor F).cohomology 2) := by
    let := (K.tensor F).finiteDimensional_cohomology 2
    apply (finrank_zero_iff (R := ℂ)).mp
    by_contra hn
    have := subsingleton_hom_tensor_of_zero hs hc.1 K
    apply hno
    exact exists_centered_second_excess (L := K.tensor F)
      ((finrank_zero_of_subsingleton (R := ℂ) (M := (K.tensor F).Hom K)).trans_lt
        (Nat.pos_of_ne_zero hn))
  exact ⟨D.finrank_one_pos_of_trivial d _ hc hg
      (D.trivial_adjoint_power_of_vanishing d hc hg hd hk hz (m + 1))
      (subsingleton_successor_sub_divisor d hu hs hz hp),
    subsingleton_successor_of_effective_power d hu hs hz hp⟩

end ComplexGeometry
