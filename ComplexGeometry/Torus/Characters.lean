module

public import ComplexGeometry.Surface.TorusCover.TorusAction
public import ComplexGeometry.Algebra.GroupExtension.Cyclic.CyclicLattice
public import ComplexGeometry.Algebra.GroupExtension.Cyclic.CyclicRelations
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Topology.Covering.Deck.CoverTower

/-!
# First Betti number of a cyclic quotient of a torus

For an affine lift with linear part A the answer is the real dimension
of the annihilator of the image of A minus the identity.
-/

public section

open Function Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E Y G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace Y] [Group G] [Finite G] (L : Submodule ℤ E)
  [DiscreteTopology L] [IsZLattice ℝ L] {p : E → Y}

omit [TopologicalSpace Y] [DiscreteTopology L] [IsZLattice ℝ L] [FiniteDimensional ℂ E] in
theorem affine_deck_conjugation {i : Multiplicative L →* deck p}
    (ht : ∀ h (z : E), i h • z = h.toAdd.val + z) {a : deck p} {A : E →ₗ[ℂ] E}
    (ha : ∀ z : E, a • z = A z + a • (0 : E)) (x y : Multiplicative L)
    (h : a * i x = i y * a) : A x.toAdd.val = y.toAdd.val := by
  have he := congrArg (fun g : deck p ↦ g • (0 : E)) h
  simp only [mul_smul, ht, add_zero] at he
  exact add_right_cancel ((ha _).symm.trans he)

theorem firstBettiNumber_of_affine_deck (hp : IsQuotientCoveringMap p (deck p))
    {i : Multiplicative L →* deck p} {φ : deck p →* G}
    (hi : Injective i) (hk : φ.ker = i.range)
    (ht : ∀ h (z : E), i h • z = h.toAdd.val + z)
    {a : deck p} (hg : ∀ g : G, ∃ n : ℕ, g = φ a ^ n)
    {A : E →ₗ[ℂ] E} (ha : ∀ z : E, a • z = A z + a • (0 : E)) :
    firstBettiNumber Y =
      finrank ℝ (((LinearMap.range (A - LinearMap.id)).restrictScalars ℝ).dualAnnihilator) := by
  have := hp.surjective.pathConnectedSpace hp.continuous
  have := FiniteDimensional.trans ℝ ℂ E
  have hgen (g : deck p) : ∃ x n, g = i x * a ^ (n : ℕ) := by
    obtain ⟨n, hn⟩ := hg (φ g)
    obtain ⟨x, hx⟩ := exists_mul_pow_of_ker_eq_range hk hn
    exact ⟨x, n, hx⟩
  have hfin : i.range.FiniteIndex := hk ▸ Subgroup.finiteIndex_ker φ
  obtain ⟨e⟩ := nonempty_realCharactersEquiv_annihilator L i hi a
    (exists_conjugate_of_ker_eq_range hk a) hgen A (affine_deck_conjugation L ht ha) hfin
  obtain ⟨t⟩ := nonempty_fundamentalGroup_equiv_of_quotient hp (p 0)
  rw [firstBettiNumber_eq_of_fundamentalGroup (p 0) t, e.rank_eq, ← finrank_eq_rank, map_natCast]

local instance : ProperSpace E := FiniteDimensional.proper ℂ E

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [MulAction G X]

/-- A generator acting freely on the torus gives a fixed-point-free affine
transformation with the prescribed determinant on the universal cover. -/
theorem exists_linear_part_of_cyclic_torus_quotient
    (e : AddAction.orbitRel.Quotient L E ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ X)
    {q : X → Y} (hq : IsQuotientCoveringMap q G) (ζ : G) (hne : ζ ≠ 1)
    (hg : ∀ g : G, ∃ n : ℕ, g = ζ ^ n)
    (hζ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun x : X ↦ ζ • x))
    {w : X → ℂ} (hw : w ∈ canonicalPower E X 1) (h₀ : ∀ x, w x ≠ 0)
    {c : ℂ} (hc : powerPullback E (fun x : X ↦ ζ • x) 1 w = c • w) :
    ∃ (A : E →ₗ[ℂ] E) (b : E), LinearMap.det A = c ∧ (∀ x : E, A x + b ≠ x) ∧
      firstBettiNumber Y =
        finrank ℝ (((LinearMap.range (A - LinearMap.id)).restrictScalars ℝ).dualAnnihilator) := by
  have hp := isQuotientCoveringMap_torus L e
  have h := isQuotientCoveringMap_comp_deck hp.isCoveringMap hq.isCoveringMap
    hp.surjective hq.surjective
  obtain ⟨i, φ, a, A, hi, _, hk, hφ, ht, hact, hd, ha⟩ :=
    exists_torus_deck_generator L e hq ζ hζ hw h₀ hc
  refine ⟨A, a • (0 : E), hd, fun x hx ↦ hne ?_, ?_⟩
  · apply hq.isCancelSMul.right_cancel' _ _ ((e ∘ translationProjection L) x)
    rw [← hφ, hact, ha, hx, one_smul]
  · exact firstBettiNumber_of_affine_deck L h hi hk ht (a := a) (by rw [hφ]; exact hg) ha

end ComplexGeometry
