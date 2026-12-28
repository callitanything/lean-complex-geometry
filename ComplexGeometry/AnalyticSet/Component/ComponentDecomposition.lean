module

public import ComplexGeometry.Manifold.Canonical.Cover.ComponentVolume
public import ComplexGeometry.Manifold.Function.PowerDecomposition

/-!
# Direct image on a component of a canonical root cover

The index set uses the degree of the selected component. It does not use
the number of sheets of the original cover.
-/

@[expose] public noncomputable section

open Function TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry.CanonicalRoot

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
  {s : canonicalPower E M n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)

/-- Inverse image in the already chosen component. -/
abbrev componentPreimage (U : Opens M) : Opens (component a) :=
  openPreimage (isLocalDiffeomorph_componentBase a) U

theorem componentPreimage_mono : Monotone (componentPreimage a) :=
  openPreimage_mono (isLocalDiffeomorph_componentBase a)

/-- The action over a given open in the base. -/
def componentDeckOn (U : Opens M) (g : componentGroup a) :
    componentPreimage a U → componentPreimage a U :=
  openDeck (isLocalDiffeomorph_componentBase a) (fun k ↦ funext (componentBase_smul a k)) U g

theorem range_componentCharacter :
    (componentCharacter a).range = rootsOfUnity (Nat.card (componentGroup a)) ℂ := by
  exact range_character_eq_rootsOfUnity (componentCharacter_injective a)

variable [T2Space M] [ConnectedSpace M]

/-- For every open in the base, expand a function on its full inverse image
as a family of sections of inverse powers. -/
def componentDecompositionOn (U : Opens M) :
    canonicalPower E (componentPreimage a U) 0 ≃ₗ[ℂ]
      ((i : Fin (Nat.card (componentGroup a))) → canonicalPower E U (-(i.val : ℤ))) :=
  powerDecompositionOn (isLocalDiffeomorph_componentBase a) (surjective_componentBase a)
    (fun g ↦ (isLocalDiffeomorph_component_smul a g).contMDiff)
    (fun g ↦ funext (componentBase_smul a g))
    (fun x y h ↦ (existsUnique_component_smul a x y h).exists)
    (componentVolume a).property (componentVolume_ne_zero a)
    (powerPullback_componentVolume_smul a)
    (fun x ↦ one_smul (componentGroup a) x) (fun g k x ↦ mul_smul g k x)
    (componentCharacter_injective a) U

variable {U V : Opens M}

theorem componentDecompositionOn_apply (u : canonicalPower E (componentPreimage a U) 0)
    (i : Fin (Nat.card (componentGroup a))) (x : componentPreimage a U) :
    (componentDecompositionOn a U u i).val ⟨componentBase a x.val, x.2⟩ =
      characterExpansion (componentCharacter_injective a)
        (fun g ↦ u.val (componentDeckOn a U g x)) i * x.val.val.value ^ (-(i.val : ℤ)) := by
  have he := powerDecompositionOn_apply (isLocalDiffeomorph_componentBase a) (surjective_componentBase a)
    (fun g ↦ (isLocalDiffeomorph_component_smul a g).contMDiff)
    (fun g ↦ funext (componentBase_smul a g))
    (fun x y h ↦ (existsUnique_component_smul a x y h).exists)
    (componentVolume a).property (componentVolume_ne_zero a)
    (powerPullback_componentVolume_smul a)
    (fun x ↦ one_smul (componentGroup a) x) (fun g k x ↦ mul_smul g k x)
    (componentCharacter_injective a) u i x
  simpa [componentDecompositionOn, componentDeckOn, openProjection,
    mapJacobian_componentBase] using he

theorem componentDecompositionOn_symm_apply
    (v : (i : Fin (Nat.card (componentGroup a))) → canonicalPower E U (-(i.val : ℤ)))
    (x : componentPreimage a U) :
    ((componentDecompositionOn a U).symm v).val x =
      ∑ i, (v i).val ⟨componentBase a x.val, x.2⟩ * x.val.val.value ^ i.val := by
  have he := powerDecompositionOn_symm_apply (isLocalDiffeomorph_componentBase a) (surjective_componentBase a)
    (fun g ↦ (isLocalDiffeomorph_component_smul a g).contMDiff)
    (fun g ↦ funext (componentBase_smul a g))
    (fun x y h ↦ (existsUnique_component_smul a x y h).exists)
    (componentVolume a).property (componentVolume_ne_zero a)
    (powerPullback_componentVolume_smul a)
    (fun x ↦ one_smul (componentGroup a) x) (fun g k x ↦ mul_smul g k x)
    (componentCharacter_injective a) v x
  simpa [componentDecompositionOn, openProjection, mapJacobian_componentBase] using he

theorem componentDecompositionOn_restrict (h : V ≤ U)
    (u : canonicalPower E (componentPreimage a U) 0) (i : Fin (Nat.card (componentGroup a))) :
    componentDecompositionOn a V (canonicalPowerRestrict (componentPreimage_mono a h) 0 u) i =
      canonicalPowerRestrict h (-(i.val : ℤ)) (componentDecompositionOn a U u i) := by
  exact powerDecompositionOn_restrict (isLocalDiffeomorph_componentBase a) (surjective_componentBase a)
    (fun g ↦ (isLocalDiffeomorph_component_smul a g).contMDiff)
    (fun g ↦ funext (componentBase_smul a g))
    (fun x y h ↦ (existsUnique_component_smul a x y h).exists)
    (componentVolume a).property (componentVolume_ne_zero a)
    (powerPullback_componentVolume_smul a)
    (fun x ↦ one_smul (componentGroup a) x) (fun g k x ↦ mul_smul g k x)
    (componentCharacter_injective a) h u i

end ComplexGeometry.CanonicalRoot
