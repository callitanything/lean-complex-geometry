module

public import ComplexGeometry.LineBundle.Root.Cover.FrameImage
public import ComplexGeometry.Sheaf.Cohomology.CohomologySum
public import ComplexGeometry.Sheaf.Coherent.FiniteCohomology
public import ComplexGeometry.Sheaf.Coherent.CartanSerre
public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.LineBundle.Root.RootCover
public import ComplexGeometry.Sheaf.DirectImage.DirectImageModule
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.TypeStar

/-!
# Cohomology of all sheets of a root covering
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.Root

open CategoryTheory CategoryTheory.Limits Module

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

omit [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem finite_fiber_base (y : M) :
    Set.Finite (base (s := s) (hn := hn) (hs := hs) ⁻¹' {y}) := by
  have h : Nat.card ↥(base (s := s) (hn := hn) (hs := hs) ⁻¹' {y}) ≠ 0 :=
    (card_fiber y).trans_ne hn.ne'
  let := Nat.finite_of_card_ne_zero h
  exact Set.toFinite _

variable [T2Space M]

/-- Include the weight zero summand, even when the covering is disconnected. -/
def cohomologyEquiv (q : ℕ) :
    (trivial E (L.Root s hn hs)).cohomology q ≃ₗ[ℂ]
      ((i : Fin n) → (L.power (-(i.val : ℤ))).cohomology q) := by
  let : NeZero n := ⟨hn.ne'⟩
  have e : (trivial E (L.Root s hn hs)).cohomology q ≃ₗ[ℂ]
      ((i : Fin (Nat.card (rootsOfUnity n ℂ))) → (L.power (-(i.val : ℤ))).cohomology q) :=
    (finiteDirectImageEquiv isLocalDiffeomorph_base.contMDiff isProperMap_base.isClosedMap
      finite_fiber_base (trivial E (L.Root s hn hs)).moduleSheaf q).trans
      ((moduleCohomologyEquiv q directImageFrameIso).trans (moduleCohomologySum q _))
  rw [Complex.card_rootsOfUnity n] at e
  exact e

theorem finrank_cohomology [FiniteDimensional ℂ E] [CompactSpace M] (q : ℕ) :
    finrank ℂ ((trivial E (L.Root s hn hs)).cohomology q) =
      ∑ i : Fin n, finrank ℂ ((L.power (-(i.val : ℤ))).cohomology q) := by
  let : ∀ i : Fin n, FiniteDimensional ℂ ((L.power (-(i.val : ℤ))).cohomology q) :=
    fun i ↦ (L.power (-(i.val : ℤ))).finiteDimensional_cohomology q
  exact (cohomologyEquiv (s := s) (hn := hn) (hs := hs) q).finrank_eq.trans
    (Module.finrank_pi_fintype ℂ)

end ComplexGeometry.LineCocycle.Root
