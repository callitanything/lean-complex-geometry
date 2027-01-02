module

public import ComplexGeometry.Manifold.Quotient.BiholomorphismGroup
public import ComplexGeometry.Surface.Inoue.Map.Biholomorphism
public import ComplexGeometry.Surface.Inoue.Map.Maps
public import ComplexGeometry.Surface.Inoue.Map.Degree
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar

/-!
# The normalizer and the automorphism group of an Inoue surface
-/

@[expose] public noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry

open InouePlane

variable {H : Subgroup UpperAffine} {X E : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  {p : InouePlane → X}

theorem UpperAffine.mem_normalizer_iff {A : UpperAffine} :
    A ∈ Subgroup.normalizer (H : Set UpperAffine) ↔
      A.MapsGroup H H ∧ (A⁻¹).MapsGroup H H := by
  constructor
  · intro h
    exact ⟨fun g ↦ (Subgroup.mem_normalizer_iff.mp h g).mp,
      fun g ↦ (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ h) g).mp⟩
  rintro ⟨ha, hi⟩
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  refine ⟨ha g, fun hg ↦ ?_⟩
  have he := hi _ hg
  rwa [show A⁻¹ * (A * g * A⁻¹) * (A⁻¹)⁻¹ = g by group] at he

namespace InouePresentation

variable (hp : InouePresentation E H p)

include hp in
/-- All choices of a lift of the same map differ by a unique target transformation. -/
theorem lifts_iff (A B : UpperAffine) :
    p ∘ A.toDiffeomorph = p ∘ B.toDiffeomorph ↔ ∃! g : H, A = g.val * B := by
  constructor
  · intro he
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
      (hp.quotient.apply_eq_iff_mem_orbit.mp (congrFun he base))
    have he' : (A.toDiffeomorph : InouePlane → InouePlane) = (g.val * B).toDiffeomorph := by
      apply hp.quotient.isCoveringMap.eq_of_comp_eq A.toDiffeomorph.continuous
        (g.val * B).toDiffeomorph.continuous _ base
      · change A • base = (g.val * B) • base
        rw [mul_smul]
        exact hg.symm
      rw [he]
      funext x
      change p (B • x) = p ((g.val * B) • x)
      rw [mul_smul]
      exact (hp.quotient.map_smul g).symm
    have hA : A = g.val * B := UpperAffine.ext_smul (fun x ↦ congrFun he' x)
    exact ⟨g, hA, fun k hk ↦ Subtype.ext (mul_right_cancel (hk.symm.trans hA))⟩
  rintro ⟨g, rfl, _⟩
  funext x
  change p ((g.val * B) • x) = p (B • x)
  rw [mul_smul]
  exact hp.quotient.map_smul g

local notation "N" => Subgroup.normalizer (H : Set UpperAffine)

def normalizerAction (A : N) : X ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ X :=
  (hp.exists_biholomorphism hp (UpperAffine.mem_normalizer_iff.mp A.property).1
    (UpperAffine.mem_normalizer_iff.mp A.property).2).choose

theorem normalizerAction_apply (A : N) (x : InouePlane) :
    hp.normalizerAction A (p x) = p (A.val • x) :=
  (congrFun (hp.exists_biholomorphism hp (UpperAffine.mem_normalizer_iff.mp A.property).1
    (UpperAffine.mem_normalizer_iff.mp A.property).2).choose_spec x).symm

def normalizerHom : N →* biholomorphismGroup E X where
  toFun A := biholomorphismEquiv.symm (hp.normalizerAction A)
  map_one' := by
    refine Subtype.ext (Homeomorph.ext fun x ↦ ?_)
    obtain ⟨y, rfl⟩ := hp.quotient.surjective x
    change hp.normalizerAction 1 (p y) = p y
    rw [hp.normalizerAction_apply, Subgroup.coe_one, one_smul]
  map_mul' A B := by
    refine Subtype.ext (Homeomorph.ext fun x ↦ ?_)
    obtain ⟨y, rfl⟩ := hp.quotient.surjective x
    change hp.normalizerAction (A * B) (p y) =
      hp.normalizerAction A (hp.normalizerAction B (p y))
    rw [hp.normalizerAction_apply, hp.normalizerAction_apply, hp.normalizerAction_apply,
      Subgroup.coe_mul, mul_smul]

theorem normalizerHom_apply (A : N) (x : InouePlane) :
    (hp.normalizerHom A).val (p x) = p (A.val • x) := hp.normalizerAction_apply A x

theorem ker_normalizerHom : hp.normalizerHom.ker = H.subgroupOf N := by
  ext A
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro h
    have he : p ∘ A.val.toDiffeomorph = p ∘ (1 : UpperAffine).toDiffeomorph := by
      funext x
      change p (A.val • x) = p ((1 : UpperAffine) • x)
      rw [← hp.normalizerHom_apply, h, one_smul]
      rfl
    obtain ⟨g, hg, _⟩ := (hp.lifts_iff _ _).mp he
    rw [hg, mul_one]
    exact g.property
  intro ha
  refine Subtype.ext (Homeomorph.ext fun x ↦ ?_)
  obtain ⟨y, rfl⟩ := hp.quotient.surjective x
  change (hp.normalizerHom A).val (p y) = p y
  rw [hp.normalizerHom_apply]
  exact hp.quotient.map_smul (⟨_, ha⟩ : H)

variable [CompactSpace X]

theorem surjective_normalizerHom : Surjective hp.normalizerHom := by
  intro f
  obtain ⟨A, ha, hi, he⟩ := hp.lift_biholomorphism hp (biholomorphismEquiv f)
  let a : N := ⟨A, UpperAffine.mem_normalizer_iff.mpr ⟨ha, hi⟩⟩
  refine ⟨a, Subtype.ext (Homeomorph.ext fun x ↦ ?_)⟩
  obtain ⟨y, rfl⟩ := hp.quotient.surjective x
  rw [hp.normalizerHom_apply]
  exact congrFun he y

/-- The quotient of the triangular normalizer by the deck group acts
faithfully and gives all holomorphic automorphisms of the surface. -/
def automorphismEquiv : (N ⧸ H.subgroupOf N) ≃* biholomorphismGroup E X :=
  (QuotientGroup.quotientMulEquivOfEq hp.ker_normalizerHom.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective hp.normalizerHom hp.surjective_normalizerHom)

theorem automorphismEquiv_apply (A : N) (x : InouePlane) :
    (hp.automorphismEquiv A).val (p x) = p (A.val • x) := hp.normalizerHom_apply A x

end InouePresentation

theorem IsInoueSurface.solvable_biholomorphismGroup (h : IsInoueSurface E X) :
    Group.IsSolvable (biholomorphismGroup E X) := by
  have := h.surface.compact
  obtain ⟨H, p, hp⟩ := h.exists_presentation
  exact Group.isSolvable_of_surjective hp.surjective_normalizerHom

end ComplexGeometry
