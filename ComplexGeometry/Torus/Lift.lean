module

public import ComplexGeometry.Torus.TranslationProjection
public import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
public import ComplexGeometry.Analysis.Lattice.Affine.Basic
import ComplexGeometry.Manifold.Covering.Lift.SimplyConnectedLift
import ComplexGeometry.Topology.Map.LocalHomeomorphism.FiniteFibers
import ComplexGeometry.Topology.Covering.Homology.PeriodicLifts
import Mathlib.Analysis.Convex.Contractible
import ComplexGeometry.Manifold.Canonical.Section.PowerDescent
import ComplexGeometry.Manifold.Covering.FiniteCover
public import ComplexGeometry.Torus.Basic

/-!
# Affine lifts of self-maps of manifolds covered by a torus

First lift to the torus and then to its vector space. The original lattice
acts on the first lift through a finite set of sheets, so a common multiple
of its periods lifts. This avoids any normality condition on the torus cover.
-/

public section

open Function Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

local instance : ProperSpace E := FiniteDimensional.proper ℂ E

variable [IsZLattice ℝ L] {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
  [IsManifold 𝓘(ℂ, E) ∞ Y] [T2Space Y] [PreconnectedSpace Y]
  {π : AddAction.orbitRel.Quotient L E → Y}
  (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π)
  {a : Y → Y} (ha : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ a)

omit [IsManifold 𝓘(ℂ, E) ∞ Y] in
include hπ ha in
theorem exists_affine_self_lift_at {x y : E}
    (hxy : π (translationProjection L y) = a (π (translationProjection L x))) :
    ∃ f : E → E, f x = y ∧ IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f ∧
      (π ∘ translationProjection L) ∘ f = a ∘ (π ∘ translationProjection L) ∧
      (∀ z, f z = fderiv ℂ f 0 z + f 0) ∧
      ∃ m : ℕ, 0 < m ∧ ∀ v ∈ L, m • fderiv ℂ f 0 v ∈ L := by
  have := compactSpace_complexTorus L
  let q := translationProjection L
  have hq := isLocalDiffeomorph_translationProjection L
  have h₁ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (a ∘ (π ∘ q)) :=
    fun z ↦ ((hq z).comp _ _ (hπ (q z))).comp _ _ (ha _)
  obtain ⟨d, hd, hs⟩ := exists_finite_local_sheets hπ
  have h : HasLocalSheets E π d := hs
  have hc := isCoveringMap_of_constant_card hπ.isLocalHomeomorph hd h.card_fiber
  obtain ⟨F, ⟨hF, hFx, he⟩, _⟩ := existsUnique_localDiffeomorph_lift hc hπ h₁ hxy
  obtain ⟨f, ⟨hf, hfx, hf'⟩, _⟩ := existsUnique_localDiffeomorph_lift
    (isCoveringMap_translationProjection L) hq hF hFx.symm
  have hp (v : E) (hv : v ∈ L) : Periodic F (d.factorial • v) := by
    apply periodic_lift_factorial hc (h.card_fiber _) hd hF.contMDiff.continuous
    rw [he]
    exact fun z ↦ congrArg (a ∘ π) (periodic_translationProjection L hv z)
  have hl (v : E) (hv : v ∈ L) (z : E) : f (z + d.factorial • v) - f z ∈ L := by
    rw [← translationProjection_eq_iff]
    change (translationProjection L ∘ f) _ = (translationProjection L ∘ f) z
    rw [hf']
    exact hp v hv z
  obtain ⟨hA, hv⟩ := affine_of_lattice_periods L (contMDiff_iff_contDiff.mp hf.contMDiff)
    (Nat.factorial_pos d) hl
  exact ⟨f, hfx, hf, by rw [Function.comp_assoc, hf', he], hA, _, Nat.factorial_pos d, hv⟩

omit [IsManifold 𝓘(ℂ, E) ∞ Y] in
include hπ ha in
theorem exists_affine_self_lift :
    ∃ f : E → E, IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f ∧
      (π ∘ translationProjection L) ∘ f = a ∘ (π ∘ translationProjection L) ∧
      (∀ z, f z = fderiv ℂ f 0 z + f 0) ∧
      ∃ m : ℕ, 0 < m ∧ ∀ v ∈ L, m • fderiv ℂ f 0 v ∈ L := by
  have := compactSpace_complexTorus L
  have hs := (surjective_of_compact_localDiffeomorph hπ).comp
    (show Surjective (translationProjection L) from Quotient.mk_surjective)
  obtain ⟨y, hy⟩ := hs (a (π (translationProjection L 0)))
  obtain ⟨f, _, hf⟩ := exists_affine_self_lift_at L hπ ha (x := 0) (y := y) hy
  exact ⟨f, hf⟩

omit [T2Space Y] [PreconnectedSpace Y] in
include hπ ha in
theorem jacobian_pow_eq_of_translation_lift {m : ℤ} {w : Y → ℂ}
    (hw : w ∈ canonicalPower E Y m) (hw₀ : ∀ y, w y ≠ 0)
    {c : ℂ} (hc : powerPullback E a m w = c • w)
    {f : E → E} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f)
    (he : (π ∘ translationProjection L) ∘ f = a ∘ (π ∘ translationProjection L)) (z : E) :
    jacobian f z ^ m = c := by
  let p := π ∘ translationProjection L
  have hq := isLocalDiffeomorph_translationProjection L
  have hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p :=
    fun x ↦ (hq x).comp _ _ (hπ _)
  obtain ⟨b, hb⟩ := powerPullback_translationProjection_const L (powerPullback_mem hπ hw)
  have hb' : powerPullback E p m w = Function.const E b :=
    (powerPullback_comp hq.contMDiff hπ.contMDiff m w).trans hb
  have hb₀ : b ≠ 0 := by
    have h : powerPullback E p m w z ≠ 0 := mul_ne_zero
      (zpow_ne_zero m (mapJacobian_ne_zero (hp z) (mem_chart_source E z)
        (mem_chart_source E (p z)))) (hw₀ _)
    rw [hb'] at h
    exact h
  have heq : powerPullback E f m (powerPullback E p m w) =
      c • powerPullback E p m w := by
    rw [← powerPullback_comp hf hp.contMDiff, show p ∘ f = a ∘ p from he,
      powerPullback_comp hp.contMDiff ha.contMDiff, hc]
    funext x
    simp only [powerPullback, Pi.smul_apply, smul_eq_mul, mul_left_comm c]
  rw [hb'] at heq
  apply mul_right_cancel₀ hb₀
  exact congrFun heq z

end ComplexGeometry
