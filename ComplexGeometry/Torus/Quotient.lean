module

public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Manifold.Canonical.Descent.CyclicQuotient
import ComplexGeometry.Manifold.Quotient.CommonQuotient
public import ComplexGeometry.Torus.TranslationProjection
import ComplexGeometry.Manifold.Canonical.Descent.VolumeCharacter
import ComplexGeometry.Manifold.Covering.Lift.LocalLift
import ComplexGeometry.Torus.Basic
import ComplexGeometry.Torus.Lift

/-!
# Free cyclic quotients of complex tori

The generator is specified by a holomorphic lift to the vector space.
Both the period condition and the orbit relation are expressed modulo
the lattice. The canonical order is determined by a single Jacobian.
-/

@[expose] public section

open Function Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

local instance torusQuotientProperSpace : ProperSpace E := FiniteDimensional.proper ℂ E

variable {f : E → E} (hL : ∀ x y, x - y ∈ L → f x - f y ∈ L)

/-- A map of the translation quotient induced by a map of the vector space. -/
noncomputable def translationQuotientMap (hL : ∀ x y, x - y ∈ L → f x - f y ∈ L) :
    AddAction.orbitRel.Quotient L E → AddAction.orbitRel.Quotient L E :=
  Quotient.lift (translationProjection L ∘ f)
    (fun x y h ↦ (translationProjection_eq_iff L).mpr
      (hL x y ((translationProjection_eq_iff L).mp (Quotient.sound h))))

omit [FiniteDimensional ℂ E] [NormedSpace ℂ E] [DiscreteTopology L] in
theorem translationQuotientMap_iterate (k : ℕ) (x : E) :
    (translationQuotientMap L hL)^[k] (translationProjection L x) =
      translationProjection L (f^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply']
    rfl

theorem contMDiff_translationQuotientMap (hf : ContDiff ℂ ∞ f) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (translationQuotientMap L hL) := by
  have hq := isLocalDiffeomorph_translationProjection L
  apply contMDiff_of_comp_surjective_localDiffeomorph hq Quotient.mk_surjective
  exact hq.contMDiff.comp (contMDiff_iff_contDiff.mpr hf)

variable [IsZLattice ℝ L]

include hL in
/-- Construct the quotient, including its orbit relation on the universal
cover. The order of the linear character may be smaller than the degree. -/
theorem exists_cyclic_quotient_of_lattice_map (hf : ContDiff ℂ ∞ f)
    {n : ℕ} (hn : 0 < n) (hp : ∀ (k : ℕ) (x : E), f^[k] x - x ∈ L ↔ n ∣ k) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ, E) ∞ Y) (π : AddAction.orbitRel.Quotient L E → Y),
      T2Space Y ∧ HasTorusCover E Y ∧ IsCoveringMap π ∧ Surjective π ∧
        IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π ∧
        (∀ x y, π (translationProjection L x) = π (translationProjection L y) ↔
          ∃ k : ℕ, f^[k] x - y ∈ L) ∧
        (∀ y, Nat.card {x // π x = y} = n) ∧
        Nonempty (Multiplicative (ZMod n) ≃* deck π) ∧
        canonicalOrder E Y = orderOf (jacobian f 0) := by
  let T := AddAction.orbitRel.Quotient L E
  have := compactSpace_complexTorus L
  let a := translationQuotientMap L hL
  have hp' (k : ℕ) (t : T) : a^[k] t = t ↔ n ∣ k := by
    obtain ⟨x, rfl⟩ := (show Surjective (translationProjection L) from Quotient.mk_surjective) t
    rw [show a = translationQuotientMap L hL from rfl, translationQuotientMap_iterate,
      translationProjection_eq_iff, hp]
  have ha := contMDiff_translationQuotientMap L hL hf
  obtain ⟨Y, tY, cY, mY, π, hY, _, _, hs, hc, hπ, he, hd, hg, horder⟩ :=
    exists_free_cyclic_quotient ha hn hp'
  refine ⟨Y, tY, cY, mY, π, hY, ⟨L, inferInstance, inferInstance, π, hπ, hs⟩, hc, hs, hπ,
    ?_, hd, hg, ?_⟩
  · intro x y
    simp only [he, translationQuotientMap_iterate, translationProjection_eq_iff]
  · obtain ⟨w, hw, h₀⟩ := mem_trivialDegrees_iff.mp (mem_trivialDegrees_translationQuotient L 1)
    have hpa : π ∘ a = π := funext (fun x ↦ ((he x (a x)).mpr ⟨1, rfl⟩).symm)
    have ha' := isLocalDiffeomorph_of_lift hπ hπ ha.continuous hpa
    obtain ⟨c, hcw, _⟩ := existsUnique_volume_multiplier hw h₀ ha'
    have hId : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (id : T → T) :=
      (Diffeomorph.refl _ _ _).isLocalDiffeomorph
    have hcj := jacobian_pow_eq_of_translation_lift L hId ha' hw h₀ hcw
      (contMDiff_iff_contDiff.mpr hf) rfl 0
    rw [zpow_one] at hcj
    rw [hcj]
    exact horder w hw h₀ c hcw

end ComplexGeometry
