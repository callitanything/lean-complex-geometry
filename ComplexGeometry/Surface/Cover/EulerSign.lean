module

import ComplexGeometry.Surface.Cover.CharacteristicNumbers
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Manifold.Covering.FiniteCover

/-!
# Preservation of the sign of the Euler number under an unramified covering
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module TauCeti

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [T2Space Y] [CompactSpace Y] [Nonempty Y]
  {p : Y → X}

/-- The degree is obtained from the finite sheets over the connected base. -/
theorem eulerChar_nonpos_iff_of_localDiffeomorph
    (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) Y
    eulerChar Y ≤ 0 ↔ eulerChar X ≤ 0 := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) Y
  obtain ⟨n,hn,hs⟩ := exists_finite_local_sheets hp
  have hc (x : X) : Nat.card {y : Y // p y = x} = n := by
    obtain ⟨U,_,_,hx,_,hu⟩ := hs x
    obtain ⟨e,_⟩ := hu x hx
    exact (Nat.card_congr e.symm).trans (Nat.card_fin _)
  change eulerChar Y ≤ 0 ↔ eulerChar X ≤ 0
  have he := eulerChar_of_localDiffeomorph hp hn hc
  rw [topologicalEulerChar_eq_eulerChar Y, topologicalEulerChar_eq_eulerChar X] at he
  rw [he]
  have hh : (0 : ℤ) < n := Int.natCast_pos.mpr hn
  exact ⟨fun h ↦ le_of_not_gt (fun hx ↦ h.not_gt (mul_pos hh hx)),
    fun hx ↦ mul_nonpos_of_nonneg_of_nonpos hh.le hx⟩

end ComplexGeometry
