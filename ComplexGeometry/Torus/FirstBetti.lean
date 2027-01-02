module

import ComplexGeometry.Torus.Fundamental
import ComplexGeometry.Surface.Hopf.Group
import ComplexGeometry.Surface.Hopf.PuncturedCover
public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedProjection
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
public import ComplexGeometry.Topology.Betti.Basic
public import TauCeti.Geometry.Manifold.Instances.HopfManifold
import ComplexGeometry.Surface.Hopf.Basic
import ComplexGeometry.Surface.Hopf.Fundamental
import ComplexGeometry.Topology.Homology.DegreeOne.HomologyStructure
import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Integral first homology of complex tori and Hopf manifolds

A compact Hopf manifold has first Betti number one. The finite torsion
summand is allowed for a general Hopf manifold. A complex torus of complex
dimension r has free first homology of rank 2r.
-/

public section

open Function Module TauCeti
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

universe u

variable {E : Type*} {Y : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

theorem IsComplexTorus.firstHomology (h : IsComplexTorus E Y) :
    Nonempty (FirstHomology Y ≃+ (Fin (2 * finrank ℂ E) → ℤ)) := by
  have := h.hasTorusCover.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace E Y
  have : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨e⟩ := h.fundamentalGroup y
  exact firstHomology_equiv_of_fundamentalGroup y e

theorem IsComplexTorus.firstBettiNumber_eq (h : IsComplexTorus E Y) :
    firstBettiNumber Y = 2 * (finrank ℂ E : ℕ∞) := by
  obtain ⟨e⟩ := h.firstHomology
  rw [firstBettiNumber, bettiNumber_eq_of_equiv_finite Y (n := 1) e, Module.finrank_pi,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]

theorem IsComplexTorus.firstBettiNumber_surface (h : IsComplexTorus E Y)
    (hd : finrank ℂ E = 2) : firstBettiNumber Y = 4 := by
  rw [h.firstBettiNumber_eq, hd]
  norm_num

variable [Nontrivial E]

theorem firstHomology_hopfManifold (c : ℂˣ) [Fact (‖(c : ℂ)‖ ≠ 1)] (hd : 2 ≤ finrank ℂ E) :
    Nonempty (FirstHomology (HopfManifold E c) ≃+ ℤ) := by
  have := (hasPuncturedCover_hopfManifold (E := E) c).connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace E (HopfManifold E c)
  have : PathConnectedSpace (HopfManifold E c) := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨y⟩ := (inferInstance : Nonempty (HopfManifold E c))
  obtain ⟨e⟩ := fundamentalGroup_hopfManifold c hd y
  exact firstHomology_equiv_of_fundamentalGroup y e

theorem firstBettiNumber_hopfManifold (c : ℂˣ) [Fact (‖(c : ℂ)‖ ≠ 1)] (hd : 2 ≤ finrank ℂ E) :
    firstBettiNumber (HopfManifold E c) = 1 := by
  obtain ⟨e⟩ := firstHomology_hopfManifold c hd
  rw [firstBettiNumber, bettiNumber_eq_of_equiv _ (n := 1) e, rank_self, map_one]

variable [T2Space Y] [CompactSpace Y]

theorem HasPuncturedCover.firstBettiNumber_eq (h : HasPuncturedCover E Y)
    (hd : 2 ≤ finrank ℂ E) : firstBettiNumber Y = 1 := by
  have := h.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace E Y
  have : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨f, hs, hf, _⟩ := h.exists_surjective_int hd y
  exact firstBettiNumber_eq_one_of_finite_kernel_int y f hs hf

theorem HasPuncturedCover.firstHomology (h : HasPuncturedCover E Y)
    (hd : 2 ≤ finrank ℂ E) :
    ∃ (A : Type u) (_ : AddCommGroup A), Finite A ∧ Nonempty (FirstHomology Y ≃+ ℤ × A) := by
  have := h.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace E Y
  have : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨f, hs, hf, _⟩ := h.exists_surjective_int hd y
  exact firstHomology_of_finite_kernel_int y f hs hf

end ComplexGeometry
