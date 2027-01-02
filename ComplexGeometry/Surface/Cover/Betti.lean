module

import ComplexGeometry.Manifold.Topology.ComplexDuality
import ComplexGeometry.Topology.Duality.FourManifold.FourEuler
public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Covering
public import ComplexGeometry.Topology.Betti.Basic

/-!
# The first two Betti numbers under finite coverings of complex surfaces
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module TauCeti

open scoped ENat

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable (d : finrank ℂ E = 2)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {p : Y → M}

include d

theorem bettiNumbers_of_finite_surface_cover (hp : IsCoveringMap p)
    {n : ℕ} (hn : 0 < n) (hc : ∀ x, Nat.card {y : Y // p y = x} = n) :
    (2 - 2 * ((firstBettiNumber Y).toNat : ℤ) + (bettiNumber Y 2).toNat) =
      n * (2 - 2 * ((firstBettiNumber M).toNat : ℤ) + (bettiNumber M 2).toNat) := by
  let := ComplexManifold.finiteCWType M 𝓘(ℂ,E) (n := ∞) (by simp)
  have hf : ∀ x, Finite ↥(p ⁻¹' {x}) :=
    fun x ↦ Nat.finite_of_card_ne_zero ((hc x).trans_ne hn.ne')
  let := hp.finiteCWType hf
  have he := eulerChar_eq_mul_of_isCoveringMap hp hf hc
  change eulerChar Y = n * eulerChar M at he
  rw [eulerChar_eq_bettiNumbers_four (complexFundamentalOrientation M (r := 1) d)
    (real_dimension_of_complex (r := 1) d),
    eulerChar_eq_bettiNumbers_four (complexFundamentalOrientation Y (r := 1) d)
    (real_dimension_of_complex (r := 1) d)] at he
  exact he

theorem second_betti_le_four_of_double_cover (hp : IsCoveringMap p)
    (hc : ∀ x, Nat.card {y : Y // p y = x} = 2) (hb : bettiNumber M 2 = 1)
    (hl : (firstBettiNumber Y).toNat ≤ 2 * (firstBettiNumber M).toNat) :
    (bettiNumber Y 2).toNat ≤ 4 := by
  have he := bettiNumbers_of_finite_surface_cover d hp (by decide : 0 < 2) hc
  rw [hb,ENat.toNat_one] at he
  norm_num at he
  omega

end ComplexGeometry
