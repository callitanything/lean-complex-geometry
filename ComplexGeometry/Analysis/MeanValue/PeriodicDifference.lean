module

import ComplexGeometry.Analysis.MeanValue.CompactSmoothing
import ComplexGeometry.Analysis.MeanValue.CompactDifference
import ComplexGeometry.Analysis.MeanValue.DiscMaximum
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Topology.Covering.Quotient
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
public import ComplexGeometry.Analysis.MeanValue.DiscKernel

/-!
# The periodic averaging equation modulo constants

The integral operator descends to continuous functions on the translation
quotient. The maximum principle and the Fredholm alternative solve the
difference equation there up to a single constant.
-/

public section

open Function Topology

namespace ComplexGeometry.DiscKernel

variable {r : ℝ} (K : DiscKernel r)

theorem solve_on_quotient {T : Type*} [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (p : ℂ → T) (hp : IsOpenMap p) (hc : Continuous p) (hs : Surjective p)
    (he : ∀ x y, p x = p y → ∀ t, p (x - t) = p (y - t)) (f : C(T, ℂ)) :
    ∃ (u : C(T, ℂ)) (c : ℂ), ∀ z, f (p z) = u (p z) - K.average (u ∘ p) z + c := by
  obtain ⟨A, hA, ha⟩ := exists_compact_smoothing p hp hc hs he K.weight
    (K.smooth.of_le (by simp)) K.compactSupport
  have hfix : ∀ u : C(T, ℂ), ∀ c : ℂ, (∀ x, u x - A u x = c) → ∀ x, u x = u (p 0) := by
    intro u c hu x
    obtain ⟨z, rfl⟩ := hs x
    have hK : IsCompact (Set.range (u ∘ p)) := by
      rw [Set.range_comp, hs.range_eq]
      exact isCompact_univ.image u.continuous
    refine K.constant_of_compact_range (u.continuous.comp hc) hK (c := c) ?_ z
    intro w
    have h' : A u (p w) = K.average (u ∘ p) w := ha u w
    rw [← h']
    exact hu _
  obtain ⟨u, c, hu⟩ := exists_sub_compact_constant (p 0) A hA hfix f
  exact ⟨u, c, fun z ↦ by rw [hu, ha]; rfl⟩

theorem solve_periodic (B : Submodule ℤ ℂ) [DiscreteTopology B] [IsZLattice ℝ B]
    (f : ℂ → ℂ) (hf : Continuous f) (hper : ∀ v : B, Periodic f (v : ℂ)) :
    ∃ (u : ℂ → ℂ) (c : ℂ), Continuous u ∧ (∀ v : B, Periodic u (v : ℂ)) ∧
      ∀ z, f z = u z - K.average u z + c := by
  let T := AddAction.orbitRel.Quotient B ℂ
  let p : ℂ → T := Quotient.mk (AddAction.orbitRel B ℂ)
  have hp : IsCoveringMap p :=
    (isAddQuotientCoveringMap_quotientMk_of_properlyDiscontinuousVAdd
      (G := B) (E := ℂ)).isCoveringMap
  have hs : Surjective p := Quotient.mk_surjective
  have hperiod (u : B) (z : ℂ) : p (z + u) = p z :=
    Quotient.sound (AddAction.orbitRel_apply.mpr (AddAction.mem_orbit_iff.mpr ⟨u, add_comm _ _⟩))
  have h : CompactSpace T := by
    apply isCompact_univ_iff.mp
    rw [← hs.range_eq]
    exact IsZLattice.isCompact_range_of_periodic B p hp.continuous
      (fun z u hu ↦ hperiod ⟨u, hu⟩ z)
  have hrel {x y} (h : p x = p y) : ∃ u : B, x = y + (u : ℂ) := by
    obtain ⟨u, hu⟩ := AddAction.mem_orbit_iff.mp (AddAction.orbitRel_apply.mp (Quotient.exact h))
    exact ⟨u, hu.symm.trans (add_comm _ _)⟩
  have he : ∀ x y, p x = p y → ∀ t, p (x - t) = p (y - t) := by
    intro x y h t
    obtain ⟨u, rfl⟩ := hrel h
    rw [add_sub_right_comm, hperiod]
  let g : T → ℂ := Quotient.lift f (by
    intro x y hxy
    obtain ⟨u, rfl⟩ := hrel (show p x = p y from Quotient.sound hxy)
    exact hper u _)
  have hg : Continuous g := continuous_quot_lift _ hf
  obtain ⟨u, c, hu⟩ := K.solve_on_quotient p hp.isOpenMap hp.continuous hs he ⟨g, hg⟩
  exact ⟨u ∘ p, c, u.continuous.comp hp.continuous, fun v z ↦ congrArg u (hperiod v z), hu⟩

end ComplexGeometry.DiscKernel
