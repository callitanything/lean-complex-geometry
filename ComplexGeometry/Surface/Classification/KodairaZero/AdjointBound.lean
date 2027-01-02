module

import ComplexGeometry.LineBundle.Growth.EffectiveComparison
import ComplexGeometry.LineBundle.Tensor.Power
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Morphism.Divisibility
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
import ComplexGeometry.LineBundle.Section.Identity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod

/-!
# Bounding adjoint powers by a single plurigenus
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

theorem LineCocycle.DividesSection.finrank_adjoint_power_le (n : ℕ) :
    finrank ℂ (((canonicalLine E X).tensor F).power n).sections ≤
      plurigenus E X ((m + 1) * n) := by
  let K := canonicalLine E X
  have he := hd.finrank_tensor_power_le (dense_nonzero hs) (dense_nonzero hu) (K.power n) n
  rw [(K.tensorPowerIso F n).finrank_eq,power_power,(K.powerAddIso _ _).finrank_eq] at he
  change _ ≤ finrank ℂ (K.power ((n : ℤ) + m * n)).sections at he
  rw [plurigenus, ← canonicalLine_sections]
  have e : ((↑((m + 1) * n) : ℤ)) = (n : ℤ) + m * n := by push_cast; ring
  rw [e]
  exact he

theorem LineCocycle.DividesSection.finrank_adjoint_power_le_one
    (hk : kodairaDimension E X ≤ 0) {n : ℕ} (hn : 0 < n) :
    finrank ℂ (((canonicalLine E X).tensor F).power n).sections ≤ 1 :=
  (hd.finrank_adjoint_power_le hs hu n).trans
    ((kodairaDimension_le_zero_iff E X).mp hk _ (Nat.mul_pos (Nat.succ_pos _) hn))

end ComplexGeometry
