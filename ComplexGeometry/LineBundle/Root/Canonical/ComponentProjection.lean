module

import ComplexGeometry.LineBundle.Projection.ProjectionDimension
public import ComplexGeometry.LineBundle.Projection.FiniteCover
public import ComplexGeometry.Manifold.Canonical.Cover.ComponentVolume
import ComplexGeometry.AnalyticSet.Component.ComponentDecomposition

/-!
# Twisted decomposition for the chosen component of a root cover

Lifted charts give Jacobian one. There is no compactness hypothesis on
the equivalence. On a compact base the dimension count only uses the
degree of the chosen component.
-/

@[expose] public noncomputable section

open Function TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry.CanonicalRoot

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
  {s : canonicalPower E M n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)
  [T2Space M] [ConnectedSpace M] {ι : Type*} (L : LineCocycle E M ι)

/-- Sections with coefficients in any line bundle pulled back to this component. -/
def componentTwistedDecomposition :
    (L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).sections ≃ₗ[ℂ]
      ((i : Fin (Nat.card (componentGroup a))) → (L.twist (-(i.val : ℤ))).sections) :=
  L.twistedDecomposition (isLocalDiffeomorph_componentBase a) (surjective_componentBase a)
    (fun g ↦ (isLocalDiffeomorph_component_smul a g).contMDiff)
    (fun g ↦ funext (componentBase_smul a g))
    (fun x y h ↦ (existsUnique_component_smul a x y h).exists)
    (componentVolume a).property (componentVolume_ne_zero a)
    (powerPullback_componentVolume_smul a)
    (fun x ↦ one_smul (componentGroup a) x) (fun g k x ↦ mul_smul g k x)
    (componentCharacter_injective a)

theorem componentTwistedDecomposition_apply
    (u : (L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).sections)
    (i : Fin (Nat.card (componentGroup a))) (x : component a) :
    (componentTwistedDecomposition a L u i).val (componentBase a x) =
      characterExpansion (componentCharacter_injective a)
        (fun g ↦ u.val (g • x)) i * x.val.value ^ (-(i.val : ℤ)) := by
  have he := L.twistedDecomposition_apply (isLocalDiffeomorph_componentBase a) (surjective_componentBase a)
    (fun g ↦ (isLocalDiffeomorph_component_smul a g).contMDiff)
    (fun g ↦ funext (componentBase_smul a g))
    (fun x y h ↦ (existsUnique_component_smul a x y h).exists)
    (componentVolume a).property (componentVolume_ne_zero a)
    (powerPullback_componentVolume_smul a)
    (fun x ↦ one_smul (componentGroup a) x) (fun g k x ↦ mul_smul g k x)
    (componentCharacter_injective a) u i x
  simpa [componentTwistedDecomposition, mapJacobian_componentBase, componentVolume_apply] using he

theorem componentTwistedDecomposition_symm_apply
    (v : (i : Fin (Nat.card (componentGroup a))) → (L.twist (-(i.val : ℤ))).sections)
    (x : component a) :
    ((componentTwistedDecomposition a L).symm v).val x =
      ∑ i, (v i).val (componentBase a x) * x.val.value ^ i.val := by
  have he := L.twistedDecomposition_symm_apply (isLocalDiffeomorph_componentBase a) (surjective_componentBase a)
    (fun g ↦ (isLocalDiffeomorph_component_smul a g).contMDiff)
    (fun g ↦ funext (componentBase_smul a g))
    (fun x y h ↦ (existsUnique_component_smul a x y h).exists)
    (componentVolume a).property (componentVolume_ne_zero a)
    (powerPullback_componentVolume_smul a)
    (fun x ↦ one_smul (componentGroup a) x) (fun g k x ↦ mul_smul g k x)
    (componentCharacter_injective a) v x
  simpa [componentTwistedDecomposition, mapJacobian_componentBase, componentVolume_apply] using he

variable [CompactSpace M]

theorem finrank_componentTwistedDecomposition :
    Module.finrank ℂ (L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).sections =
      ∑ i : Fin (Nat.card (componentGroup a)), Module.finrank ℂ (L.twist (-(i.val : ℤ))).sections := by
  exact L.finrank_twistedDecomposition (isLocalDiffeomorph_componentBase a) (surjective_componentBase a)
    (fun g ↦ (isLocalDiffeomorph_component_smul a g).contMDiff)
    (fun g ↦ funext (componentBase_smul a g))
    (fun x y h ↦ (existsUnique_component_smul a x y h).exists)
    (componentVolume a).property (componentVolume_ne_zero a)
    (powerPullback_componentVolume_smul a)
    (fun x ↦ one_smul (componentGroup a) x) (fun g k x ↦ mul_smul g k x)
    (componentCharacter_injective a)

theorem exists_le_finrank_component_twist {k : ℕ}
    (hk : Nat.card (componentGroup a) * k ≤
      Module.finrank ℂ (L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).sections) :
    ∃ i : Fin (Nat.card (componentGroup a)), k ≤ Module.finrank ℂ (L.twist (-(i.val : ℤ))).sections := by
  exact L.exists_le_finrank_twist (isLocalDiffeomorph_componentBase a) (surjective_componentBase a)
    (fun g ↦ (isLocalDiffeomorph_component_smul a g).contMDiff)
    (fun g ↦ funext (componentBase_smul a g))
    (fun x y h ↦ (existsUnique_component_smul a x y h).exists)
    (componentVolume a).property (componentVolume_ne_zero a)
    (powerPullback_componentVolume_smul a)
    (fun x ↦ one_smul (componentGroup a) x) (fun g k x ↦ mul_smul g k x)
    (componentCharacter_injective a) hk

end ComplexGeometry.CanonicalRoot
