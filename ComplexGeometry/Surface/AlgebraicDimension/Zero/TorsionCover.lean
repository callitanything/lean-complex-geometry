module

import ComplexGeometry.Surface.Classification.Table.ClassVIINumerics
import ComplexGeometry.Surface.AlgebraicDimension.Zero.Irregularity
import ComplexGeometry.Surface.Cover.Betti
import ComplexGeometry.Manifold.Canonical.Descent.CoverInvariance
import ComplexGeometry.Manifold.Meromorphic.CoverDimension
public import ComplexGeometry.LineBundle.Chern.Basic
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.LineBundle.Cohomology.ThreeTermEuler
import ComplexGeometry.LineBundle.Exponential.TorsionBetti
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Root.Component.Degree
import ComplexGeometry.LineBundle.Root.Cover.Euler
import ComplexGeometry.LineBundle.Root.RootCover
import ComplexGeometry.Sheaf.Comparison.ANNS.LineCohomology
import ComplexGeometry.Sheaf.Duality.Dimensions
import ComplexGeometry.Topology.Betti.BettiDuality

/-!
# Numerical invariants of a finite cover of a class VII surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle ANNSComparison SerreDuality

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  {p : Y → X} {n : ℕ}

/-- The numerical conclusion for a finite unramified cover whose holomorphic
Euler characteristic vanishes. -/
theorem classVII_cover_of_euler_zero (hVII : IsClassVII E X)
    (ha : algebraicDimension E X = 0) (hb : bettiNumber X 2 = 0)
    (hp : IsCoveringMap p) (hd : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p)
    (hn : 0 < n) (hf : ∀ x, Nat.card {y : Y // p y = x} = n)
    (hχ : structureEulerChar E Y = 0) :
    IsClassVII E Y ∧ algebraicDimension E Y = 0 ∧ bettiNumber Y 2 = 0 := by
  have hdY : algebraicDimension E Y = 0 :=
    (algebraicDimension_eq_of_compact_localDiffeomorph hd).trans ha
  have hk : kodairaDimension E Y = ⊥ :=
    (kodairaDimension_eq_of_compact_localDiffeomorph hd).trans hVII.2.1
  have hpgen := (kodairaDimension_eq_bot_iff E Y).mp hk 1 (by decide)
  unfold plurigenus at hpgen
  rw [← canonicalLine_sections, Nat.cast_one, (canonicalLine E Y).power_one] at hpgen
  have htwo := dual_structure E Y (model E hVII.1.dimension)
  rw [hpgen] at htwo
  have hvan (q : ℕ) (hq : 3 ≤ q) : Subsingleton (holomorphicCohomology E Y q) :=
    vanishes_structure E Y (model E hVII.1.dimension) (by omega)
  have he := structureEulerChar_three_terms hvan
  rw [hχ, htwo] at he
  have hq : finrank ℂ (holomorphicCohomology E Y 1) = 1 := by omega
  have hbound : firstBettiNumber Y ≤ 1 :=
    firstBettiNumber_le_one_of_irregularity_le_one hdY (by omega)
  have hboundNat : (firstBettiNumber Y).toNat ≤ 1 := ENat.toNat_le_of_le_natCast hbound
  have htop := bettiNumbers_of_finite_surface_cover hVII.1.dimension hp hn hf
  rw [hVII.2.2, hb] at htop
  simp only [ENat.toNat_one, ENat.toNat_zero, Nat.cast_zero, Nat.cast_one] at htop
  have hfirst : (firstBettiNumber Y).toNat = 1 := by omega
  have hsecond : (bettiNumber Y 2).toNat = 0 := by omega
  let := TauCeti.ComplexManifold.finiteCWType Y 𝓘(ℂ,E) (n := ∞) (by simp)
  have hfirst' : firstBettiNumber Y = 1 := by
    have h := congrArg (fun k : ℕ ↦ (k : ℕ∞)) hfirst
    simpa only [Nat.cast_one, ENat.natCast_toNat (bettiNumber_ne_top_of_finiteCW Y 1)] using h
  have hsecond' : bettiNumber Y 2 = 0 := by
    have h := congrArg (fun k : ℕ ↦ (k : ℕ∞)) hsecond
    simpa only [Nat.cast_zero, ENat.natCast_toNat (bettiNumber_ne_top_of_finiteCW Y 2)] using h
  exact ⟨⟨⟨inferInstance,inferInstance,inferInstance,inferInstance,hVII.1.dimension⟩,hk,hfirst'⟩,
    hdY,hsecond'⟩

/-- A third root cover retaining its defining line and tautological frame. -/
theorem IsClassVII.exists_third_root_cover (hVII : IsClassVII E X)
    (ha : algebraicDimension E X = 0) (hb : bettiNumber X 2 = 0) :
    ∃ (T : LineCocycle E X X) (s : (T.power (3 : ℕ)).sections)
      (hs : ∀ x, s.val x ≠ 0),
      T.firstChern = 0 ∧ orderOf T.picardClass = 3 ∧
      ∃ (hconn : ConnectedSpace (T.Root s (by decide) hs)),
        letI := hconn
        IsClassVII E (T.Root s (by decide) hs) ∧
          algebraicDimension E (T.Root s (by decide) hs) = 0 ∧
          bettiNumber (T.Root s (by decide) hs) 2 = 0 ∧
          (T.pullback (LineCocycle.Root.isLocalDiffeomorph_base
            (s := s) (hn := (by decide : 0 < 3)) (hs := hs)).contMDiff).IsTrivial := by
  have h3 : 0 < (3 : ℕ) := by decide
  obtain ⟨T,hc,ho⟩ := LineCocycle.exists_firstChern_eq_zero_orderOf E
    (by rw [hVII.2.2]; decide) (n := 3) h3
  obtain ⟨s,hs⟩ := (T.isTrivial_natPower_iff 3).mpr (dvd_of_eq ho)
  let : ConnectedSpace (T.Root s h3 hs) :=
    LineCocycle.Root.connectedSpace_of_orderOf ho.symm
  have hχ : structureEulerChar E (T.Root s h3 hs) = 0 := by
    rw [LineCocycle.Root.structureEulerChar_eq_mul hc, hVII.irregularity_and_euler.2.2, mul_zero]
  have h := classVII_cover_of_euler_zero hVII ha hb
    (LineCocycle.Root.isCoveringMap_base (s := s) (hn := h3) (hs := hs))
    (LineCocycle.Root.isLocalDiffeomorph_base (s := s) (hn := h3) (hs := hs))
    h3 (LineCocycle.Root.card_fiber (s := s) (hn := h3) (hs := hs)) hχ
  exact ⟨T,s,hs,hc,ho,inferInstance,h.1,h.2.1,h.2.2,
    LineCocycle.Root.isTrivial_pullback⟩

end ComplexGeometry
