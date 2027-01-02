module

import ComplexGeometry.Manifold.Covering.Lift.SimplyConnectedLift
import ComplexGeometry.Manifold.Quotient.CommonQuotient
import ComplexGeometry.Topology.Map.LocalHomeomorphism.FiniteFibers
import ComplexGeometry.Topology.Covering.Homology.PeriodicLifts
import Mathlib.Analysis.Convex.Contractible
public import ComplexGeometry.Topology.Lattice.TranslationPeriods
public import ComplexGeometry.Torus.TranslationProjection
import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
import ComplexGeometry.Manifold.Covering.FiniteCover
import ComplexGeometry.Manifold.Covering.Lift.LocalLift
public import ComplexGeometry.Torus.Basic
public import ComplexGeometry.Surface.TorusCover.TorusCoverOrder
public import ComplexGeometry.Torus.Deck
public import ComplexGeometry.Torus.Lift
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import ComplexGeometry.Surface.TorusCover.TorusRecognition

/-!
# Finite covers of tori and of manifolds covered by tori

The lift of a covering projection from a vector space to a finite cover
has enough periods to span the vector space over the reals. When the base
is itself a torus these periods describe the entire fibers of the lift.
-/

public section

open Function Module
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [T2Space X] [PreconnectedSpace X]
  [TopologicalSpace Y] [ChartedSpace E Y] [T2Space Y] {π : X → Y}

local instance : ProperSpace E := FiniteDimensional.proper ℂ E

omit [FiniteDimensional ℂ E] [ChartedSpace E X] [T2Space X] [PreconnectedSpace X]
    [ChartedSpace E Y] [T2Space Y] in
theorem isZLattice_periods_of_finite_cover (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hc : IsCoveringMap π) {d : ℕ} (hd : 0 < d)
    (hcard : ∀ y, Nat.card {x : X // π x = y} = d) {f : E → X} (hf : Continuous f)
    [DiscreteTopology (translationPeriods f)] (hp : ∀ v ∈ L, Periodic (π ∘ f) v) :
    IsZLattice ℝ (translationPeriods f) := by
  refine ⟨top_unique ?_⟩
  rw [← IsZLattice.span_top (K := ℝ) (L := L)]
  apply Submodule.span_le.mpr
  intro v hv
  obtain ⟨k, hk, _, hvk⟩ := exists_periodic_lift hc (hcard _) hd hf (hp v hv)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hm : k • v ∈ Submodule.span ℝ (translationPeriods f : Set E) :=
    Submodule.subset_span hvk
  change v ∈ Submodule.span ℝ (translationPeriods f : Set E)
  simpa only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hk', one_smul] using
    (Submodule.smul_mem _ (k : ℝ)⁻¹ hm)

omit [ChartedSpace E Y] [T2Space Y] in
theorem exists_torus_factorization (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {f : E → X} (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f)
    (hp : ∀ v ∈ L, Periodic f v) :
    ∃ u : AddAction.orbitRel.Quotient L E → X,
      IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ u ∧ Surjective u ∧
        u ∘ translationProjection L = f := by
  have := compactSpace_complexTorus L
  let u := Quotient.lift (s := AddAction.orbitRel L E) f (by
    intro x y h
    have hv := (translationProjection_eq_iff L).mp (Quotient.sound h)
    simpa only [add_sub_cancel] using hp (x - y) hv y)
  have hu : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ u :=
    isLocalDiffeomorph_of_comp_surjective_localDiffeomorph
      (isLocalDiffeomorph_translationProjection L) Quotient.mk_surjective hf
  exact ⟨u, hu, surjective_of_compact_localDiffeomorph hu, rfl⟩

variable [CompactSpace X] [Nonempty X] [PreconnectedSpace Y]

theorem exists_periodic_localDiffeomorph_lift (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) {p : E → Y}
    (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p) (hper : ∀ v ∈ L, Periodic p v) :
    ∃ (f : E → X) (_ : DiscreteTopology (translationPeriods f)),
      IsZLattice ℝ (translationPeriods f) ∧ IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f ∧
        Surjective f ∧ π ∘ f = p := by
  obtain ⟨d, hd, hs⟩ := exists_finite_local_sheets hπ
  have h : HasLocalSheets E π d := hs
  have hc := isCoveringMap_of_constant_card hπ.isLocalHomeomorph hd h.card_fiber
  obtain ⟨f, hf, he⟩ := exists_localDiffeomorph_lift hc
    (surjective_of_compact_localDiffeomorph hπ) hπ hp
  let B := translationPeriods f
  let : DiscreteTopology B := discrete_translationPeriods hf.isLocalHomeomorph
  have hl : IsZLattice ℝ B := isZLattice_periods_of_finite_cover L hc hd h.card_fiber
    hf.contMDiff.continuous (by rw [he]; exact hper)
  obtain ⟨u, _, hu, huf⟩ := exists_torus_factorization B hf (fun _ hv ↦ hv)
  have hsur : Surjective f := huf ▸ hu.comp (show Surjective (translationProjection B) from
    Quotient.mk_surjective)
  exact ⟨f, inferInstance, hl, hf, hsur, he⟩

/-- In all dimensions, admitting a torus cover is invariant under passing
to a finite connected unramified cover. -/
theorem hasTorusCover_iff_of_compact_localDiffeomorph
    (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) :
    HasTorusCover E X ↔ HasTorusCover E Y := by
  constructor
  · rintro ⟨L, hL, hl, u, hu, hs⟩
    exact ⟨L, hL, hl, π ∘ u, fun z ↦ (hu z).comp _ _ (hπ _),
      (surjective_of_compact_localDiffeomorph hπ).comp hs⟩
  · rintro ⟨L, _, _, u, hu, _⟩
    have hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (u ∘ translationProjection L) :=
      fun z ↦ (isLocalDiffeomorph_translationProjection L z).comp _ _ (hu _)
    obtain ⟨f, hB, hl, hf, _, _⟩ := exists_periodic_localDiffeomorph_lift L hπ hp
      (fun _ hv ↦ (periodic_translationProjection L hv).comp u)
    obtain ⟨g, hg, hs, _⟩ := exists_torus_factorization (translationPeriods f) hf (fun _ hv ↦ hv)
    exact ⟨_, hB, hl, g, hg, hs⟩

/-- Every connected compact unramified cover of a complex torus is a
complex torus, without a restriction on dimension. -/
theorem IsComplexTorus.of_compact_localDiffeomorph
    (h : IsComplexTorus E Y) (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) :
    IsComplexTorus E X := by
  obtain ⟨L, _, _, ⟨e⟩⟩ := h
  let p := e ∘ translationProjection L
  have hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p :=
    fun z ↦ (isLocalDiffeomorph_translationProjection L z).comp _ _ (e.isLocalDiffeomorph _)
  obtain ⟨f, hB, hl, hf, hs, he⟩ := exists_periodic_localDiffeomorph_lift L hπ hp
    (fun _ hv ↦ (periodic_translationProjection L hv).comp e)
  let B := translationPeriods f
  have hfib (x y : E) : x - y ∈ B ↔ f x = f y := by
    constructor
    · intro hv
      simpa only [add_sub_cancel] using hv y
    · intro hxy
      have hv : x - y ∈ L := (translationProjection_eq_iff L).mp (e.injective
        ((congrFun he x).symm.trans ((congrArg π hxy).trans (congrFun he y))))
      have ht : π ∘ (fun z ↦ f (z + (x - y))) = π ∘ f := by
        funext z
        exact (congrFun he _).trans ((congrArg e (periodic_translationProjection L hv z)).trans
          (congrFun he z).symm)
      have hc := hf.contMDiff.continuous
      have htrans := (T2Space.isSeparatedMap π).eq_of_comp_eq hπ.isLocalHomeomorph.isLocallyInjective
        (hc.comp (continuous_id.add (continuous_const (y := x - y)))) hc ht y
        (by simpa using hxy)
      exact fun z ↦ congrFun htrans z
  obtain ⟨a, _⟩ := exists_diffeomorph_of_same_fibers (isLocalDiffeomorph_translationProjection B)
    Quotient.mk_surjective hf hs (fun x y ↦ (translationProjection_eq_iff B).trans (hfib x y))
  exact ⟨B, hB, hl, ⟨a⟩⟩

end ComplexGeometry
