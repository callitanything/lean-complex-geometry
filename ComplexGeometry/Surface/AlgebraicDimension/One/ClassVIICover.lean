module
import ComplexGeometry.Surface.Classification.Table.RulingDimension
import ComplexGeometry.Surface.Cover.Betti
import ComplexGeometry.Manifold.Meromorphic.CoverDimension
import ComplexGeometry.Manifold.Canonical.Descent.CoverInvariance
import ComplexGeometry.Manifold.Covering.FiniteCover
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Topology.Betti.BettiDuality
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-! # Class VII under finite covers in algebraic dimension one -/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology ENat
namespace ComplexGeometry
open Module TauCeti

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] {p : Y → X}

/-- A compact connected unramified cover preserves class VII and the vanishing second Betti number in algebraic dimension one. -/
theorem classVII_cover_of_algebraicDimension_one (hVII : IsClassVII E X)
    (ha : algebraicDimension E X = 1) (hb : bettiNumber X 2 = 0)
    (hd : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p) :
    IsClassVII E Y ∧ algebraicDimension E Y = 1 ∧ bettiNumber Y 2 = 0 := by
  have haY : algebraicDimension E Y = 1 := (algebraicDimension_eq_of_compact_localDiffeomorph hd).trans ha
  have hk : kodairaDimension E Y = ⊥ := (kodairaDimension_eq_of_compact_localDiffeomorph hd).trans hVII.2.1
  have hb1 : firstBettiNumber Y = 1 := firstBetti_eq_one_of_bot_of_algebraicDimension_one hVII.1.dimension haY hk
  obtain ⟨n,hn,hlocal⟩ := exists_finite_local_sheets hd
  have hcard (x : X) : Nat.card {y : Y // p y = x} = n := by
    obtain ⟨U,_,_,hx,_,hu⟩ := hlocal x
    obtain ⟨e,_⟩ := hu x hx
    exact (Nat.card_congr e.symm).trans (Nat.card_fin _)
  have hp := (finiteCovering_of_compact_localDiffeomorph hd).1
  have htop := bettiNumbers_of_finite_surface_cover hVII.1.dimension hp hn hcard
  rw [hVII.2.2,hb,hb1] at htop
  simp only [ENat.toNat_one, ENat.toNat_zero, Nat.cast_zero, Nat.cast_one] at htop
  have hsecond : (bettiNumber Y 2).toNat = 0 := by omega
  let := TauCeti.ComplexManifold.finiteCWType Y 𝓘(ℂ,E) (n := ∞) (by simp)
  have hsecond' : bettiNumber Y 2 = 0 := by
    have h := congrArg (fun k : ℕ ↦ (k : ℕ∞)) hsecond
    simpa only [Nat.cast_zero, ENat.natCast_toNat (bettiNumber_ne_top_of_finiteCW Y 2)] using h
  exact ⟨⟨⟨inferInstance,inferInstance,inferInstance,inferInstance,hVII.1.dimension⟩,hk,hb1⟩,haY,hsecond'⟩
end ComplexGeometry
