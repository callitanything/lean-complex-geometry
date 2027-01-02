module

import ComplexGeometry.Surface.Kodaira.Map.MapTower
import ComplexGeometry.Topology.GroupAction.Orbit.VerticalImage
public import ComplexGeometry.Algebra.Affine.FiberMap
public import ComplexGeometry.Surface.Kodaira.Presentation
public import ComplexGeometry.Surface.Kodaira.Tower
import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLift
import ComplexGeometry.Topology.Covering.Homology.LiftPowers

/-!
# The affine deck group on the plane over a Kodaira surface
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

theorem AffineFiberMap.fst_iterate_sub (A : AffineFiberMap) (n : ℕ) (x y : ℂ × ℂ) :
    (A.apply^[n] x).1 - (A.apply^[n] y).1 = A.a ^ n * (x.1 - y.1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ', AffineFiberMap.apply,
      AffineFiberMap.apply, add_sub_add_right_eq_sub, ← mul_sub, ih, mul_assoc]

theorem AffineFiberMap.vertical_of_torsion (A : AffineFiberMap) {c : ℂ} (hc : c ≠ 0)
    (he : A.r * c = c * star A.a * A.a) (ha : IsOfFinOrder A.a) :
    A.r = 1 := by
  have hu := (IsPrimitiveRoot.orderOf A.a).norm'_eq_one (orderOf_pos_iff.mpr ha).ne'
  have hh : star A.a * A.a = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    simp
  apply mul_right_cancel₀ hc
  rw [he, mul_assoc, hh, mul_one, one_mul]

namespace IsPrimaryKodairaCover

variable {E V Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace V] [ChartedSpace E V] [TopologicalSpace Y] [ChartedSpace E Y] [T2Space Y]
  {d : KodairaData} {p : ℂ × ℂ → V} {π : V → Y} (h : IsPrimaryKodairaCover E π)
  (hp : d.IsPresentation E p)

include h hp

theorem plane_deck (g : deck (π ∘ p)) :
    ∃ A : AffineFiberMap, (∀ x : ℂ × ℂ, g • x = A.apply x) ∧ IsOfFinOrder A.a ∧ A.r = 1 := by
  have := h.primary.1.manifold
  have := h.primary.1.hausdorff
  have hc := (hp.primary_iff h.primary.1.dimension).mp h.primary
  have hπ : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ (π ∘ p) :=
    fun z ↦ (hp.localDiffeomorph z).comp _ _ (h.localDiffeomorph _)
  let f := fun x : ℂ × ℂ ↦ g • x
  have he : (π ∘ p) ∘ f = π ∘ p := deck.comp_eq g
  have hd : Differentiable ℂ f := by
    have hf : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ f :=
      contMDiff_of_lift_models hπ (continuous_const_smul g) (by rw [he]; exact hπ.contMDiff)
    exact (contMDiff_iff_contDiff.mp hf).differentiable (by simp)
  obtain ⟨A, hA, hrel⟩ := h.affine_of_periods hp hp hc hd (fun x y hxy ↦
    (congrFun he x).trans ((congrArg π hxy).trans (congrFun he y).symm))
  have hmul (n : ℕ) (x : ℂ × ℂ) : g ^ n • x = A.apply^[n] x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, ih, iterate_succ_apply']; exact congrFun hA _
  have ha : IsOfFinOrder A.a := by
    obtain ⟨n, hn, H⟩ := exists_pow_deckPostcomp h.finiteCovering.1 h.finiteCovering.2
      hp.quotient.continuous
    obtain ⟨l, hl⟩ := H g
    obtain ⟨k, hk⟩ := exists_smul_lift_period hp.quotient continuous_id l
      (fun x ↦ deck.proj_smul l x)
    have hm (x : ℂ × ℂ) : A.apply^[n] x = k • x := by
      rw [← hmul, ← hl, deckPostcomp_smul]
      exact hk x
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨n, hn, ?_⟩
    have h₁ := A.fst_iterate_sub n (1, 0) 0
    simpa [hm, KodairaData.smul_apply] using h₁.symm
  exact ⟨A, congrFun hA, ha, A.vertical_of_torsion hc hrel ha⟩

theorem not_surjective_vertical (b : ℂ) :
    ¬ Surjective (fun w : ℂ ↦ π (p (b, w))) := by
  apply ComplexGeometry.not_surjective_vertical (h.plane_quotient hp) _ b
  intro g z w
  obtain ⟨A, ha, _⟩ := h.plane_deck hp g
  rw [ha, ha]
  rfl

end IsPrimaryKodairaCover

end ComplexGeometry
