module

public import ComplexGeometry.LineBundle.Root.Canonical.ComponentCohomology
public import ComplexGeometry.LineBundle.Root.Canonical.ComponentProjection
public import ComplexGeometry.Sheaf.Coherent.FiniteCohomologyZero

/-!
# Agreement with the decomposition of sections

Degree zero of the sheaf calculation recovers each coefficient of the
explicit expansion in the chosen component coordinate.
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace ComplexGeometry.CanonicalRoot

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
  {s : canonicalPower E M n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)
  [T2Space M] [ConnectedSpace M] {ι : Type*} (L : LineCocycle E M ι)


theorem componentTwistedCohomology_zero (x : (L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).cohomology 0)
    (i : Fin (Nat.card (componentGroup a))) :
    (L.twist (-(i.val : ℤ))).cohomologyZero (componentTwistedCohomology a L 0 x i) =
      componentTwistedDecomposition a L ((L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).cohomologyZero x) i := by
  apply ((L.twist (-(i.val : ℤ))).sectionsTopEquiv).injective
  simp only [LineCocycle.cohomologyZero, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [componentTwistedCohomology_apply]
  change moduleCohomologyZero _ (moduleCohomologyMap 0
    ((componentTwistedDirectImageIso a L).hom ≫ biproduct.π _ i)
      (finiteDirectImageEquiv (isLocalDiffeomorph_componentBase a).contMDiff
        (isProperMap_componentBase a).isClosedMap (finite_fibre_componentBase a)
        (L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).moduleSheaf 0 x)) = _
  rw [moduleCohomologyZero_naturality, finiteDirectImageEquiv_zero]
  unfold componentTwistedDirectImageIso
  erw [L.twistedDirectImageIso_hom_π_app
    (isLocalDiffeomorph_componentBase a) (surjective_componentBase a)
    (fun g ↦ (isLocalDiffeomorph_component_smul a g).contMDiff)
    (fun g ↦ funext (componentBase_smul a g))
    (fun x y h ↦ (existsUnique_component_smul a x y h).exists)
    (componentVolume a).property (componentVolume_ne_zero a)
    (powerPullback_componentVolume_smul a)
    (fun x ↦ one_smul (componentGroup a) x) (fun g k x ↦ mul_smul g k x)
    (componentCharacter_injective a)]
  let D := L.twistedDecompositionOn
    (isLocalDiffeomorph_componentBase a) (surjective_componentBase a)
    (fun g ↦ (isLocalDiffeomorph_component_smul a g).contMDiff)
    (fun g ↦ funext (componentBase_smul a g))
    (fun x y h ↦ (existsUnique_component_smul a x y h).exists)
    (componentVolume a).property (componentVolume_ne_zero a)
    (powerPullback_componentVolume_smul a)
    (fun x ↦ one_smul (componentGroup a) x) (fun g k x ↦ mul_smul g k x)
    (componentCharacter_injective a) ⊤
  let u := (L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).sectionsTopEquiv.symm
    (moduleCohomologyZero (L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).moduleSheaf x)
  have hu0 : (L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).sectionsTopEquiv u =
      (moduleCohomologyZero (L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).moduleSheaf) x :=
    LinearEquiv.apply_symm_apply _ _
  let v : (j : Fin (Nat.card (componentGroup a))) → (L.twist (-(j.val : ℤ))).sectionsOn ⊤ :=
    fun j ↦ (L.twist (-(j.val : ℤ))).sectionsTopEquiv (componentTwistedDecomposition a L u j)
  have he : D ((L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).sectionsTopEquiv u) = v := by
    apply D.symm.injective
    erw [D.symm_apply_apply]
    apply Subtype.ext
    funext z
    have h₁ := L.twistedDecompositionOn_symm_apply
      (isLocalDiffeomorph_componentBase a) (surjective_componentBase a)
      (fun g ↦ (isLocalDiffeomorph_component_smul a g).contMDiff)
      (fun g ↦ funext (componentBase_smul a g))
      (fun x y h ↦ (existsUnique_component_smul a x y h).exists)
      (componentVolume a).property (componentVolume_ne_zero a)
      (powerPullback_componentVolume_smul a)
      (fun x ↦ one_smul (componentGroup a) x) (fun g k x ↦ mul_smul g k x)
      (componentCharacter_injective a)
      v z
    rw [h₁]
    have h₂ := componentTwistedDecomposition_symm_apply a L (componentTwistedDecomposition a L u) z.val
    rw [(componentTwistedDecomposition a L).symm_apply_apply] at h₂
    have hu := (L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).sectionsTopEquiv_apply u z
    rw [hu, h₂]
    apply Finset.sum_congr rfl
    intro j hj
    simp [v, LineCocycle.sectionsTopEquiv_apply, mapJacobian_componentBase,
      componentVolume_apply, openProjection]
  rw [← hu0]
  exact congrFun he i

end ComplexGeometry.CanonicalRoot
