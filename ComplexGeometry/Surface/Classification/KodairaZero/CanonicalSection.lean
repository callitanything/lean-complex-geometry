module

import ComplexGeometry.Surface.Classification.KodairaZero.AdjointBound
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Morphism.Divisibility
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Two effective coprime canonical degrees in Kodaira dimension zero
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

include hs hu hd

theorem LineCocycle.DividesSection.plurigenus_one_pos_of_successor
    (hk : kodairaDimension E X ≤ 0)
    (ht : 0 < finrank ℂ (((canonicalLine E X).tensor F).power (↑(m + 1 : ℕ))).sections) :
    0 < plurigenus E X 1 := by
  have hp := ht.trans_le (hd.finrank_adjoint_power_le hs hu (m + 1))
  have hm : 0 < plurigenus E X m :=
    (plurigenus_pos_iff E X m).mpr ⟨u.val, by
      rw [← canonicalLine_sections]
      exact u.property, fun e ↦ hu (Subtype.ext e)⟩
  rw [plurigenus_pos_iff_firstPluricanonicalDegree_dvd E X hk] at hm hp ⊢
  have hc : Nat.Coprime m (m + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m)
  have he : Nat.gcd m ((m + 1) * (m + 1)) = 1 := (hc.mul_right hc).gcd_eq_one
  exact he ▸ Nat.dvd_gcd hm hp

end ComplexGeometry
