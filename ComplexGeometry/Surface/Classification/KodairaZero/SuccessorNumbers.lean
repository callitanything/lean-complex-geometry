module

import ComplexGeometry.Surface.Classification.KodairaZero.Irregularity
import ComplexGeometry.Surface.Classification.KodairaZero.CanonicalSection
import ComplexGeometry.Surface.AlgebraicDimension.ThreeTermFormula
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.Classification.KodairaZero.AdjointBound
import ComplexGeometry.Surface.MinimalModel.CanonicalDegrees
import ComplexGeometry.Manifold.Canonical.Ring.GrowthMultiples
import ComplexGeometry.LineBundle.Twist.Basic
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# The three cohomology dimensions of the successor adjoint power
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections}
  {m : ℕ} {u : ((canonicalLine E X).power m).sections}
  (hs : s ≠ 0) (hu : u ≠ 0) (hd : DividesSection s u)
  (hm : IsMinimalSurface E X) (hk : kodairaDimension E X = 0)
  (ha : algebraicDimension E X = 2)
  (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤ firstBettiNumber X)
  (hg : finrank ℂ (holomorphicCohomology E X 2) = plurigenus E X 1)
  (hf : F.intersectionNumber hm.dimension F = 0)
  (ho : (canonicalLine E X).intersectionNumber hm.dimension F = 0)

include hm hk ha hb hg hf ho hs hu hd

theorem IsMinimalSurface.irregularity_of_successor_adjoint
    (ht : let T := ((canonicalLine E X).tensor F).power (↑(m + 1 : ℕ))
          0 < finrank ℂ (T.cohomology 1) ∧ Subsingleton (T.cohomology 2)) :
    finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ plurigenus E X 1 = 1 := by
  by_cases hq : 2 ≤ finrank ℂ (holomorphicCohomology E X 1)
  · exact hm.irregularity_of_full_periods_of_kodairaDimension_zero hk rfl hb hq
  have hkk : (canonicalLine E X).intersectionNumber hm.dimension (canonicalLine E X) = 0 :=
    hm.canonicalSquare_eq_zero_of_kodairaDimension_lt_two (by simp [hk]) (by simp [hk])
  let T := ((canonicalLine E X).tensor F).power (↑(m + 1 : ℕ))
  have he := surfaceRiemannRoch_three_terms_of_algebraicDimension_two hm.dimension ha T
  have h₁ : 0 < finrank ℂ (T.cohomology 1) := ht.1
  have : Subsingleton (T.cohomology 2) := ht.2
  rw [finrank_zero_of_subsingleton (M := T.cohomology 2), hg] at he
  simp only [T,intersectionNumber_power_left, intersectionNumber_power_right,
    intersectionNumber_tensor_left, intersectionNumber_tensor_right,
    intersectionNumber_comm hm.dimension F (canonicalLine E X),hkk,hf,ho,add_zero,mul_zero,
    sub_zero] at he
  have h₀ := hd.finrank_adjoint_power_le_one hs hu hk.le (n := m + 1) (Nat.succ_pos m)
  have hn : 0 < finrank ℂ T.sections := by unfold T at h₁ ⊢; omega
  have hp := hd.plurigenus_one_pos_of_successor hs hu hk.le hn
  unfold T at h₁
  omega

end ComplexGeometry
