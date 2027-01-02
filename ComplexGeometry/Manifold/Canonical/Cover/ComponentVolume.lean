module

public import ComplexGeometry.Manifold.Canonical.Cover.RootComponent
import ComplexGeometry.Manifold.Canonical.Descent.QuotientOrder
public import ComplexGeometry.Manifold.SectionWeight.WeightDescent
public import ComplexGeometry.Manifold.Canonical.Section.PowerRestriction
public import ComplexGeometry.Manifold.Canonical.Descent.VolumeCharacter
import ComplexGeometry.Manifold.Canonical.Cover.CyclicCover
import ComplexGeometry.Topology.Map.LocalHomeomorphism.FiniteFibers

/-!
# The tautological volume form on a connected component of a root cover

The restricted frame transforms by the inclusion of the stabilizer. On a
compact connected base this recovers the canonical order, even when the
initial frame has nonminimal degree.
-/

@[expose] public noncomputable section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry.CanonicalRoot

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
  {s : canonicalPower E M n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)

/-- The restricted tautological frame. -/
def componentVolume : canonicalPower E (component a) 1 :=
  canonicalPowerToOpen (component a) 1 volume

@[simp]
theorem componentVolume_apply (x : component a) :
    (componentVolume a).val x = x.val.value := by
  rfl

theorem componentVolume_ne_zero (x : component a) : (componentVolume a).val x ≠ 0 := by
  exact value_ne_zero x.val

theorem mapJacobian_componentBase (x : component a) :
    mapJacobian E (componentBase a) x (componentBase a x) x = 1 := by
  have h := mapJacobian_comp (contMDiff_subtypeVal (U := component a)).contMDiffAt
    (isLocalDiffeomorph_base x.val).contMDiffAt
  change mapJacobian E (componentBase a) x (componentBase a x) x =
    mapJacobian E base x.val x.val.base x.val * mapJacobian E (Subtype.val : component a → _) x x.val x at h
  rw [h, mapJacobian_base (mem_chart_source E x.val), mapJacobian_subtypeVal, mul_one]

theorem powerPullback_componentBase (m : ℤ) (v : M → ℂ) :
    powerPullback E (componentBase a) m v = v ∘ componentBase a := by
  funext x
  simp [powerPullback, mapJacobian_componentBase]

theorem componentVolume_pow (x : component a) :
    (componentVolume a).val x ^ n = powerPullback E (componentBase a) n s.val x := by
  rw [componentVolume_apply, powerPullback_componentBase]
  exact x.val.equation

theorem powerPullback_componentVolume_smul (g : componentGroup a) :
    powerPullback E (fun x : component a ↦ g • x) 1 (componentVolume a).val =
      (componentCharacter a g : ℂ) • (componentVolume a).val := by
  have hmap : Set.MapsTo (fun r : CanonicalRoot s hn hs ↦ g.val • r)
      (component a : Set _) (component a : Set _) := fun x hx ↦ (g • (⟨x, hx⟩ : component a)).property
  have h := powerPullback_openRestrict (U := component a) (T := component a)
    (isLocalDiffeomorph_smul g.val).contMDiff hmap 1 volume.val
  rw [powerPullback_volume_smul] at h
  exact h

variable [T2Space M]

instance instCompactSpaceComponent [CompactSpace M] : CompactSpace (component a) := by
  exact isCompact_iff_compactSpace.mp ((isClosed_connectedComponent (x := a)).isCompact)

theorem volumeCharacter_componentVolume [CompactSpace M] :
    volumeCharacter (componentVolume a).property (componentVolume_ne_zero a)
      (isLocalDiffeomorph_component_smul a) = componentCharacter a := by
  apply MonoidHom.ext
  intro g
  apply (existsUnique_volume_multiplier (componentVolume a).property (componentVolume_ne_zero a)
    (isLocalDiffeomorph_component_smul a g)).unique
  · exact powerPullback_eq_volumeCharacter _ _ _ _
  · exact powerPullback_componentVolume_smul a g

variable [ConnectedSpace M]

theorem isProperMap_componentBase : IsProperMap (componentBase a) := by
  apply isProperMap_of_constant_card (d := Nat.card (componentGroup a))
    (isLocalDiffeomorph_componentBase a).isLocalHomeomorph
  · exact Nat.card_pos
  · exact card_fiber_componentBase a

/-- Sections on the base correspond to functions with the indicated weight. -/
def componentWeightDescent (i : ℤ) :
    weightFunctions E (fun (g : componentGroup a) (x : component a) ↦ g • x)
      (componentCharacter a) i ≃ₗ[ℂ] canonicalPower E M (-i) :=
  weightDescent (isLocalDiffeomorph_componentBase a) (surjective_componentBase a)
    (fun g ↦ (isLocalDiffeomorph_component_smul a g).contMDiff)
    (fun g ↦ funext (componentBase_smul a g))
    (fun x y h ↦ (existsUnique_component_smul a x y h).exists)
    (componentVolume a).property (componentVolume_ne_zero a)
    (powerPullback_componentVolume_smul a) i

theorem componentWeightDescent_apply {i : ℤ}
    (u : weightFunctions E (fun (g : componentGroup a) (x : component a) ↦ g • x)
      (componentCharacter a) i) (x : component a) :
    (componentWeightDescent a i u).val (componentBase a x) = u.val x * x.val.value ^ (-i) := by
  have h := congr_fun (powerPullback_weightDescent (isLocalDiffeomorph_componentBase a)
    (surjective_componentBase a) (fun g ↦ (isLocalDiffeomorph_component_smul a g).contMDiff)
    (fun g ↦ funext (componentBase_smul a g))
    (fun x y h ↦ (existsUnique_component_smul a x y h).exists)
    (componentVolume a).property (componentVolume_ne_zero a)
    (powerPullback_componentVolume_smul a) u) x
  simpa [componentWeightDescent, powerPullback_componentBase] using h

theorem componentWeightDescent_symm_apply {i : ℤ} (v : canonicalPower E M (-i))
    (x : component a) :
    ((componentWeightDescent a i).symm v).val x = v.val (componentBase a x) * x.val.value ^ i := by
  have h := congr_fun (weightDescent_symm_apply (isLocalDiffeomorph_componentBase a)
    (surjective_componentBase a) (fun g ↦ (isLocalDiffeomorph_component_smul a g).contMDiff)
    (fun g ↦ funext (componentBase_smul a g))
    (fun x y h ↦ (existsUnique_component_smul a x y h).exists)
    (componentVolume a).property (componentVolume_ne_zero a)
    (powerPullback_componentVolume_smul a) v) x
  simpa [componentWeightDescent, powerPullback_componentBase] using h

theorem card_componentGroup_eq_canonicalOrder [CompactSpace M] :
    Nat.card (componentGroup a) = canonicalOrder E M := by
  have h := canonicalOrder_eq_card_volumeCharacter (componentVolume a).property
    (componentVolume_ne_zero a) (isLocalDiffeomorph_component_smul a)
    (isLocalDiffeomorph_componentBase a) (surjective_componentBase a)
    (componentBase_smul a) (fun x y h ↦ (existsUnique_component_smul a x y h).exists)
  rw [volumeCharacter_componentVolume] at h
  exact (Nat.card_congr (MonoidHom.ofInjective (componentCharacter_injective a)).toEquiv).trans h.symm

end ComplexGeometry.CanonicalRoot
