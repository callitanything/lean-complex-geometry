module

import ComplexGeometry.Surface.MinimalModel.Torsion
import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
public import ComplexGeometry.Manifold.Canonical.Ring.PlurigenusPeriod
public import ComplexGeometry.Surface.MinimalModel.Basic
import ComplexGeometry.Surface.MinimalModel.Invariants
import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownComposition

/-!
# Distinguishing canonical order from the first pluricanonical degree under blowdown
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.MinimalModel

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X)

omit [CompactSpace X] [ConnectedSpace X] in
theorem firstPluricanonicalDegree_eq :
    firstPluricanonicalDegree E X = firstPluricanonicalDegree E M.Space := by
  simp only [firstPluricanonicalDegree,M.plurigenus_eq]

omit [ConnectedSpace X] in
/-- A positive number of point blowups destroys finite canonical order. -/
theorem canonicalOrder_eq_ite_steps :
    canonicalOrder E X = if M.steps = 0 then canonicalOrder E M.Space else 0 := by
  split
  · next h =>
      obtain ⟨φ,_⟩ := (show IsBlowdownSequence E 0 M.projection from h ▸ M.sequence).exists_equiv_of_zero
      exact Nat.dvd_antisymm (canonicalOrder_dvd_of_localDiffeomorph (fun x ↦ φ.isLocalDiffeomorph x))
        (canonicalOrder_dvd_of_localDiffeomorph (fun x ↦ φ.symm.isLocalDiffeomorph x))
  · next h =>
      exact Nat.eq_zero_of_not_pos fun ht ↦
        h (M.minimal_iff_steps_eq_zero.mp (isMinimalSurface_of_canonicalOrder_pos M.finrank ht))

/-- Finite order on the target can always be read off from the canonical
ring of the source, including when the source itself has order zero. -/
theorem firstPluricanonicalDegree_eq_order (ht : 0 < canonicalOrder E M.Space) :
    firstPluricanonicalDegree E X = canonicalOrder E M.Space := by
  rw [M.firstPluricanonicalDegree_eq]
  exact firstPluricanonicalDegree_eq_order_of_torsion E M.Space ht
    ((mem_trivialDegrees_iff_order_dvd E M.Space _).mpr (dvd_refl _))

end ComplexGeometry.MinimalModel
