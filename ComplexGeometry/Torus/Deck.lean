module

public import ComplexGeometry.Torus.Lift
public import ComplexGeometry.Topology.Lattice.TranslationPeriods
import ComplexGeometry.Algebra.Affine.Rigidity
import ComplexGeometry.Topology.Map.LocalHomeomorphism.FiniteFibers
public import ComplexGeometry.Torus.TranslationProjection
import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
import ComplexGeometry.Manifold.Canonical.Section.PowerDescent
import ComplexGeometry.Manifold.Covering.FiniteCover
public import ComplexGeometry.Torus.Basic

/-!
# Deck transformations over a manifold covered by a torus

The linear parts of the iterates of an affine deck transformation repeat.
The induced lifts into the torus are determined by one value in a finite
fiber. Two equal lifts there differ by a lattice translation upstairs.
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

omit [IsZLattice ℝ L] [FiniteDimensional ℂ E] in
theorem difference_constant_of_translationProjection {f g : E → E}
    (hf : Continuous f) (hg : Continuous g)
    (he : translationProjection L ∘ f = translationProjection L ∘ g) (x : E) :
    f x - g x = f 0 - g 0 := by
  let D : E → L := fun t ↦ ⟨f t - g t, (translationProjection_eq_iff L).mp (congrFun he t)⟩
  have hD : Continuous D := (hf.sub hg).subtype_mk _
  have h : D x = D 0 := (isPreconnected_range hD).subsingleton
    (Set.mem_range_self _) (Set.mem_range_self _)
  exact congrArg Subtype.val h

omit [IsManifold 𝓘(ℂ, E) ∞ Y] in
include hπ in
theorem exists_equal_powers_of_torus_lift {f : E → E} (hf : Continuous f)
    (he : (π ∘ translationProjection L) ∘ f = π ∘ translationProjection L)
    {A : E →ₗ[ℂ] E} (ha : ∀ z, f z = A z + f 0) :
    ∃ i j : ℕ, i ≠ j ∧ A ^ i = A ^ j := by
  have := compactSpace_complexTorus L
  let q := translationProjection L
  obtain ⟨d, hd, hs⟩ := exists_finite_local_sheets hπ
  have h : HasLocalSheets E π d := hs
  have hc := isCoveringMap_of_constant_card hπ.isLocalHomeomorph hd h.card_fiber
  have hp (k : ℕ) : π ∘ (q ∘ f^[k]) = π ∘ q := by
    induction k with
    | zero => rfl
    | succ k ih =>
      funext z
      rw [comp_apply, comp_apply, iterate_succ_apply']
      exact (congrFun he (f^[k] z)).trans (congrFun ih z)
  have hi (k : ℕ) (z : E) : f^[k] z = (A ^ k) z + f^[k] 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ha, ih, map_add, ha (f^[k] 0),
        pow_succ', mul_apply_eq_comp, add_assoc]
  let F := {x // π x = π (q 0)}
  have : Finite F := Nat.finite_of_card_ne_zero
    ((h.card_fiber (π (q 0))).trans_ne hd.ne')
  let b : ℕ → F := fun k ↦ ⟨q (f^[k] 0), congrFun (hp k) 0⟩
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite b
  have hq := (isCoveringMap_translationProjection L).continuous
  have ht := hc.eq_of_comp_eq (hq.comp (hf.iterate i)) (hq.comp (hf.iterate j))
    ((hp i).trans (hp j).symm) 0 (congrArg Subtype.val heq)
  refine ⟨i, j, hij, ?_⟩
  ext z
  have hdiff := difference_constant_of_translationProjection L (hf.iterate i) (hf.iterate j) ht z
  rw [hi i z, hi j z, add_sub_add_comm] at hdiff
  exact sub_eq_zero.mp (add_right_cancel (hdiff.trans (zero_add _).symm))

include hπ in
/-- If the canonical bundle is trivial, two lifts of a point differ by a
translation preserving the entire projection. -/
theorem torus_fiber_eq_iff_period (hE : finrank ℂ E = 2)
    (hY : canonicalOrder E Y = 1) (x y : E) :
    π (translationProjection L x) = π (translationProjection L y) ↔
      x - y ∈ translationPeriods (π ∘ translationProjection L) := by
  let p := π ∘ translationProjection L
  rw [mem_translationPeriods]
  constructor
  · intro hxy
    have hId : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (id : Y → Y) :=
      (Diffeomorph.refl _ _ _).isLocalDiffeomorph
    obtain ⟨f, hfy, hf, he, hA, _⟩ := exists_affine_self_lift_at L hπ hId (x := y) (y := x) hxy
    have he' : p ∘ f = p := he
    by_cases hf₀ : ∃ z, f z = z
    · obtain ⟨z, hz⟩ := hf₀
      have hinj := (hπ.isLocalHomeomorph.comp
        (isCoveringMap_translationProjection L).isLocalHomeomorph).isLocallyInjective
      have ht := (T2Space.isSeparatedMap p).eq_of_comp_eq hinj hf.contMDiff.continuous
        continuous_id he' z hz
      rw [← hfy, ht, id_eq, sub_self]
      exact fun z ↦ by rw [add_zero]
    let A : E →ₗ[ℂ] E := (fderiv ℂ f 0).toLinearMap
    obtain ⟨w, hw, hw₀⟩ := mem_trivialDegrees_iff.mp ((canonicalOrder_eq_one_iff E Y).mp hY)
    have hIdw : powerPullback E (id : Y → Y) 1 w = (1 : ℂ) • w := by
      funext z
      simp only [powerPullback, id_eq, mapJacobian_local_id (Filter.EventuallyEq.refl _ _),
        zpow_one, one_mul, one_smul]
    have hd : LinearMap.det A = 1 := by
      have h := jacobian_pow_eq_of_translation_lift L hπ hId hw hw₀ hIdw hf.contMDiff he 0
      rw [zpow_one] at h
      exact h
    have hfree (z : E) : A z + f 0 ≠ z := fun hz ↦ hf₀ ⟨z, (hA z).trans hz⟩
    obtain ⟨i, j, hij, hp⟩ := exists_equal_powers_of_torus_lift L hπ hf.contMDiff.continuous
      he' (A := A) hA
    have hlin := linearPart_eq_one_of_no_fixed_point hE A (f 0) hfree hd hij hp
    have htrans (z : E) : f z = z + f 0 := (hA z).trans (by
      change A z + _ = _
      rw [hlin]; rfl)
    intro z
    rw [← hfy, htrans, add_sub_cancel_left, ← htrans]
    exact congrFun he' z
  · intro hv
    have h : p (y + (x - y)) = p y := hv y
    rwa [add_sub_cancel] at h

end ComplexGeometry
