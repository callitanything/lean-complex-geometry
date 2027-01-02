module

public import ComplexGeometry.Topology.Covering.Deck.LiftedDeck
public import ComplexGeometry.Torus.Lift
public import Mathlib.Analysis.Convex.Contractible
public import ComplexGeometry.Torus.TranslationProjection
public import Mathlib.Topology.Covering.Deck
import ComplexGeometry.Topology.Covering.Deck.CoverTower
public import ComplexGeometry.Torus.Basic

/-!
# An affine generator on the universal cover of a torus quotient

Lift a generator of a cyclic quotient of a torus to the vector space.
The lattice acts by translations, and conjugation by the lift is given by
its complex linear part. The determinant can be read from a volume form.
-/

public section

open Function Module
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X Y G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [ConnectedSpace X]
  [TopologicalSpace Y] [Group G] [MulAction G X]
  (L : Submodule ℤ E) [DiscreteTopology L]

local instance : ProperSpace E := FiniteDimensional.proper ℂ E

variable [IsZLattice ℝ L]
  (e : AddAction.orbitRel.Quotient L E ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ X)

omit [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [ConnectedSpace X] [IsZLattice ℝ L] in
theorem isQuotientCoveringMap_torus :
    IsQuotientCoveringMap (e ∘ translationProjection L) (Multiplicative L) := by
  have h := isAddQuotientCoveringMap_quotientMk_of_properlyDiscontinuousVAdd (G := L) (E := E)
  exact (h.toMultiplicative _ _).homeomorph_comp e.toHomeomorph

theorem affine_of_volume_lift {α : X → X} (hα : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ α)
    {w : X → ℂ} (hw : w ∈ canonicalPower E X 1) (h₀ : ∀ x, w x ≠ 0)
    {c : ℂ} (hc : powerPullback E α 1 w = c • w) {f : E → E} (hf : Continuous f)
    (he : (e ∘ translationProjection L) ∘ f = α ∘ (e ∘ translationProjection L)) :
    ∃ A : E →ₗ[ℂ] E, LinearMap.det A = c ∧ ∀ z, f z = A z + f 0 := by
  obtain ⟨F, hF₀, hF, heF, hA, _⟩ := exists_affine_self_lift_at L e.isLocalDiffeomorph hα
    (x := 0) (y := f 0) (congrFun he 0)
  have hh : F = f := (isQuotientCoveringMap_torus L e).isCoveringMap.eq_of_comp_eq
    hF.contMDiff.continuous hf (heF.trans he.symm) 0 hF₀
  subst F
  have hdet := jacobian_pow_eq_of_translation_lift L e.isLocalDiffeomorph hα hw h₀ hc
    hF.contMDiff he 0
  rw [zpow_one] at hdet
  exact ⟨(fderiv ℂ f 0).toLinearMap, hdet, hA⟩

/-- The generator and lattice of deck transformations on vector space.
The projection to the cyclic group is recorded with its kernel and action. -/
theorem exists_torus_deck_generator {q : X → Y} (hq : IsQuotientCoveringMap q G)
    (ζ : G) (hζ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun x : X ↦ ζ • x))
    {w : X → ℂ} (hw : w ∈ canonicalPower E X 1) (h₀ : ∀ x, w x ≠ 0)
    {c : ℂ} (hc : powerPullback E (fun x : X ↦ ζ • x) 1 w = c • w) :
    let p := e ∘ translationProjection L
    ∃ (i : Multiplicative L →* deck (q ∘ p)) (φ : deck (q ∘ p) →* G)
      (a : deck (q ∘ p)) (A : E →ₗ[ℂ] E),
      Injective i ∧ Surjective φ ∧ φ.ker = i.range ∧ φ a = ζ ∧
      (∀ h (x : E), i h • x = h.toAdd.val + x) ∧ (∀ g x, φ g • p x = p (g • x)) ∧
      LinearMap.det A = c ∧ ∀ z : E, a • z = A z + a • (0 : E) := by
  let p := e ∘ translationProjection L
  have hp : IsQuotientCoveringMap p (Multiplicative L) := isQuotientCoveringMap_torus L e
  have h := isQuotientCoveringMap_comp_deck hp.isCoveringMap hq.isCoveringMap
    hp.surjective hq.surjective
  obtain ⟨i, φ, hi, hφ, hk, ht, hg⟩ := exists_exact_deck_tower hp hq h
  obtain ⟨a, ha⟩ := hφ ζ
  have he : p ∘ (fun z : E ↦ a • z) = (fun x : X ↦ ζ • x) ∘ p := by
    funext z
    exact (hg a z).symm.trans (by rw [ha]; rfl)
  obtain ⟨A, hd, hA⟩ := affine_of_volume_lift L e hζ hw h₀ hc (continuous_const_smul a) he
  exact ⟨i, φ, a, A, hi, hφ, hk, ha, ht, hg, hd, hA⟩

end ComplexGeometry
