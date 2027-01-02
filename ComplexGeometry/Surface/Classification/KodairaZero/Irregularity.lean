module

import ComplexGeometry.Surface.OneForm.WedgePair
import ComplexGeometry.Surface.Classification.KodairaZero.PeriodRank
import ComplexGeometry.Manifold.OneForm.Holomorphic.PeriodIndependence
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.OneForm.Wedge
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Manifold.Canonical.Ring.Truncation

/-!
# Irregularity and geometric genus in Kodaira dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module holomorphicOneForms

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (hk : kodairaDimension E X = 0)
  {q : ℕ} (hq : finrank ℂ (holomorphicCohomology E X 1) = q)
  (hb : ((2 * q : ℕ) : ℕ∞) ≤ firstBettiNumber X)

private theorem card_le_pair {V W : Type} [AddCommMonoid V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {f : Fin q → V} (hi : LinearIndependent ℂ f) {P : V →ₗ[ℂ] W × W} (hp : Injective P) :
    q ≤ finrank ℂ W + finrank ℂ W := by
  have hh : LinearIndependent ℂ (P ∘ f) :=
    hi.map_of_injective_injectiveₛ id P.toAddMonoidHom injective_id hp (fun a v ↦ P.map_smul a v)
  have hc := hh.fintype_card_le_finrank
  rwa [Fintype.card_fin, finrank_prod] at hc

private theorem card_pair_eq {n : ℕ} (h : 2 ≤ q) (h' : q ≤ n + n) (hn : n ≤ 1) :
    q = 2 ∧ n = 1 := by omega

private theorem card_le_wedges (e : Basis (Fin 2) ℂ E) {α : Fin q → holomorphicOneForms E X}
    (hi : LinearIndependent ℂ α) {i j : Fin q} (hj : wedge e (α i) (α j) ≠ 0) :
    q ≤ finrank ℂ (canonicalPower E X 1) + finrank ℂ (canonicalPower E X 1) := by
  let := finiteDimensional_canonicalPower E X 1
  exact card_le_pair (W := canonicalPower E X 1) hi (P := (wedge e (α i)).prod (wedge e (α j)))
    (injective_wedge_pair e hj)

include hk in
theorem card_of_nonzero_wedge_of_kodairaDimension_zero (h : 2 ≤ q)
    (e : Basis (Fin 2) ℂ E) {α : Fin q → holomorphicOneForms E X}
    (hi : LinearIndependent ℂ α) {i j : Fin q} (hj : wedge e (α i) (α j) ≠ 0) :
    q = 2 ∧ plurigenus E X 1 = 1 := by
  have hc := card_le_wedges e hi hj
  have hle := (kodairaDimension_le_zero_iff E X).mp hk.le 1 Nat.one_pos
  rw [plurigenus, Nat.cast_one] at hle ⊢
  exact card_pair_eq h hc hle

include hm hk hq hb

/-- Two independent periods force geometric genus one. The pair of
wedges then embeds all period forms into a space of dimension two. -/
theorem IsMinimalSurface.irregularity_of_full_periods_of_kodairaDimension_zero (h : 2 ≤ q) :
    q = 2 ∧ plurigenus E X 1 = 1 := by
  obtain ⟨b,U,g,α,hU,hg,hl,ha,hi⟩ := exists_independent_period_lifts hq hb
  let D : LatticePrimitives E X (Submodule.span ℤ (range b)) := ⟨U,hU,g,α,hg,hl,ha⟩
  let e := finBasisOfFinrankEq ℂ E hm.dimension
  let i : Fin q := ⟨0, by omega⟩
  obtain ⟨j,hj⟩ := D.exists_wedge_ne_zero_of_kodairaDimension_zero hm hk hi e
    (by rwa [Fintype.card_fin]) i
  exact card_of_nonzero_wedge_of_kodairaDimension_zero hk h e
    (α := D.forms) hi (i := i) (j := j) hj

end ComplexGeometry
