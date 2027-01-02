module

public import ComplexGeometry.Surface.TorusCover.TorusRecognition
public import ComplexGeometry.Algebra.Affine.Coordinates
public import ComplexGeometry.Torus.Lift
import Mathlib.RingTheory.Finiteness.Prod
public import ComplexGeometry.Surface.TorusCover.TorusCoverOrder
public import ComplexGeometry.Torus.Basic
public import ComplexGeometry.Torus.Deck
public import ComplexGeometry.Torus.TranslationProjection

/-!
# Diagonal coordinates for a fixed-point-free automorphism of a torus

A nontrivial volume multiplier gives two distinct eigenvalues. A change
of origin on the second eigenspace removes its translation. The lattice
in these coordinates need not be a product.
-/

public section

open Function Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]

private def shift (v : ℂ × ℂ) : (ℂ × ℂ) ≃ₘ[ℂ] (ℂ × ℂ) :=
  { toEquiv := Equiv.addRight v
    contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
    contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff }

local instance : ProperSpace E := FiniteDimensional.proper ℂ E

theorem IsComplexTorus.exists_diagonal_coordinates (h : IsComplexTorus E X) (hE : finrank ℂ E = 2)
    {α : X → X} (hα : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ α) (hfix : ∀ x, α x ≠ x)
    {w : X → ℂ} (hw : w ∈ canonicalPower E X 1) (h₀ : ∀ x, w x ≠ 0)
    {c : ℂ} (hc : powerPullback E α 1 w = c • w) (hne : c ≠ 1) :
    ∃ (L : Submodule ℤ (ℂ × ℂ)) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      ∃ (π : ℂ × ℂ → X) (b : ℂ), IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ π ∧
        Surjective π ∧ (∀ x y, π x = π y ↔ x - y ∈ L) ∧
        ∀ z w, π (z + b, c * w) = α (π (z, w)) := by
  have := h.hasTorusCover.connectedSpace
  obtain ⟨P, _, _, ⟨t⟩⟩ := h
  obtain ⟨f, hf, he, hA, _⟩ := exists_affine_self_lift P t.isLocalDiffeomorph hα
  let A : E →ₗ[ℂ] E := (fderiv ℂ f 0).toLinearMap
  have hd : LinearMap.det A = c := by
    have hdet := jacobian_pow_eq_of_translation_lift P t.isLocalDiffeomorph hα hw h₀ hc
      hf.contMDiff he 0
    rw [zpow_one] at hdet
    exact hdet
  have hfree (x : E) : A x + f 0 ≠ x := by
    intro h
    have hx : f x = x := (hA x).trans h
    exact hfix _ ((congrFun he x).symm.trans (congrArg (t ∘ translationProjection P) hx))
  obtain ⟨e, hg⟩ := exists_affine_coordinates hE A (f 0) hfree (hd.trans_ne hne)
  let r := (e.symm.restrictScalars ℝ).toContinuousLinearEquiv
  let L := ZLattice.comap ℝ P r.toLinearMap
  let u := e (f 0)
  let v : ℂ := u.2 / (1 - c)
  let d := (shift (0, v)).trans e.symm.toContinuousLinearEquiv.toDiffeomorph
  let p := t ∘ translationProjection P
  let π := p ∘ d
  have hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p :=
    fun x ↦ (isLocalDiffeomorph_translationProjection P x).comp _ _ (t.isLocalDiffeomorph _)
  have hs : Surjective p := t.surjective.comp
    (show Surjective (translationProjection P) from Quotient.mk_surjective)
  refine ⟨L, inferInstance, inferInstance, π, u.1, fun x ↦
    (d.isLocalDiffeomorph x).comp _ _ (hp _), hs.comp d.surjective, ?_, ?_⟩
  · intro x y
    change t (translationProjection P (d x)) = t (translationProjection P (d y)) ↔
      e.symm (x - y) ∈ P
    refine t.injective.eq_iff.trans ?_
    rw [translationProjection_eq_iff]
    change e.symm (x + (0, v)) - e.symm (y + (0, v)) ∈ P ↔ _
    rw [← map_sub, add_sub_add_right_eq_sub]
  · intro z w
    have hv : (1 - c) * v = u.2 :=
      mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hne))
    have ht : d (z + u.1, c * w) = f (d (z, w)) := by
      apply e.injective
      rw [hA]
      change e (e.symm ((z + u.1, c * w) + (0, v))) =
        e (A (e.symm ((z, w) + (0, v))) + f 0)
      rw [map_add e (A _) _, hg, hd, e.apply_symm_apply, e.apply_symm_apply]
      apply Prod.ext
      · change z + u.1 + 0 = z + 0 + u.1
        simp
      · change c * w + v = c * (w + v) + u.2
        linear_combination hv
    exact (congrArg p ht).trans (congrFun he (d (z, w)))

end ComplexGeometry
