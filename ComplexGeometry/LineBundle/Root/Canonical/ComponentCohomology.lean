module

public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.LineBundle.Projection.ProjectionSheaf
public import ComplexGeometry.Sheaf.Cohomology.CohomologySum
public import ComplexGeometry.Sheaf.DirectImage.DirectImageModule
public import ComplexGeometry.Sheaf.Coherent.FiniteCohomology

/-!
# Cohomology of canonical root components

The number of summands is intrinsic to the chosen component. The base
need not be compact. Use exactness of the finite direct image and
additivity of cohomology to obtain the formula in all degrees.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff

namespace ComplexGeometry.CanonicalRoot

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
  {s : canonicalPower E M n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)
  [T2Space M] [ConnectedSpace M] {ι : Type*} (L : LineCocycle E M ι)


/-- The component covering has finite fibres even for nonminimal exponents. -/
theorem finite_fibre_componentBase (y : M) :
    Set.Finite (componentBase a ⁻¹' {y}) := by
  have hcard : Nat.card ↥(componentBase a ⁻¹' {y}) ≠ 0 := by
    rw [show Nat.card ↥(componentBase a ⁻¹' {y}) = Nat.card (componentGroup a) from card_fibre_componentBase a y]
    exact Nat.card_pos.ne'
  let : Finite ↥(componentBase a ⁻¹' {y}) := Nat.finite_of_card_ne_zero hcard
  exact Set.toFinite _

/-- Direct image of an arbitrary line pulled back to the component. -/
def componentTwistedDirectImageIso :
    (holomorphicPushforward (isLocalDiffeomorph_componentBase a).contMDiff).obj
      (L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).moduleSheaf ≅
    ⨁ fun i : Fin (Nat.card (componentGroup a)) ↦ (L.twist (-(i.val : ℤ))).moduleSheaf :=
  L.twistedDirectImageIso (isLocalDiffeomorph_componentBase a) (surjective_componentBase a)
    (fun g ↦ (isLocalDiffeomorph_component_smul a g).contMDiff)
    (fun g ↦ funext (componentBase_smul a g))
    (fun x y h ↦ (existsUnique_component_smul a x y h).exists)
    (componentVolume a).property (componentVolume_ne_zero a)
    (powerPullback_componentVolume_smul a)
    (fun x ↦ one_smul (componentGroup a) x) (fun g k x ↦ mul_smul g k x)
    (componentCharacter_injective a)

/-- Cohomology of the structure sheaf upstairs. -/
def componentCohomology (q : ℕ) :
    moduleCohomology (.unit (holomorphicStructureSheaf E (component a))) q ≃ₗ[ℂ]
      ((i : Fin (Nat.card (componentGroup a))) →
        moduleCohomology (canonicalPowerModule E M (-(i.val : ℤ))) q) :=
  (finiteDirectImageEquiv (isLocalDiffeomorph_componentBase a).contMDiff
    (isProperMap_componentBase a).isClosedMap (finite_fibre_componentBase a)
    (.unit _) q).trans
  ((moduleCohomologyEquiv q (componentDirectImageModuleIso a)).trans
    (moduleCohomologySum q _))

/-- The projection formula for cohomology of a pulled-back line. -/
def componentTwistedCohomology (q : ℕ) :
    (L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).cohomology q ≃ₗ[ℂ]
      ((i : Fin (Nat.card (componentGroup a))) →
        (L.twist (-(i.val : ℤ))).cohomology q) :=
  (finiteDirectImageEquiv (isLocalDiffeomorph_componentBase a).contMDiff
    (isProperMap_componentBase a).isClosedMap (finite_fibre_componentBase a)
    (L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).moduleSheaf q).trans
  ((moduleCohomologyEquiv q (componentTwistedDirectImageIso a L)).trans
    (moduleCohomologySum q _))

/-- The component is the cohomology map of the sheaf projection. -/
theorem componentTwistedCohomology_apply (q : ℕ)
    (x : (L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).cohomology q)
    (i : Fin (Nat.card (componentGroup a))) :
    componentTwistedCohomology a L q x i =
      moduleCohomologyMap q ((componentTwistedDirectImageIso a L).hom ≫
        biproduct.π (fun j : Fin (Nat.card (componentGroup a)) ↦
          (L.twist (-(j.val : ℤ))).moduleSheaf) i)
        (finiteDirectImageEquiv (isLocalDiffeomorph_componentBase a).contMDiff
          (isProperMap_componentBase a).isClosedMap (finite_fibre_componentBase a)
          (L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).moduleSheaf q x) := by
  change moduleCohomologySum q _ (moduleCohomologyMap q (componentTwistedDirectImageIso a L).hom
    (finiteDirectImageEquiv (isLocalDiffeomorph_componentBase a).contMDiff
      (isProperMap_componentBase a).isClosedMap (finite_fibre_componentBase a)
      (L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).moduleSheaf q x)) i = _
  rw [moduleCohomologySum_apply, moduleCohomologyMap_comp]

theorem componentTwistedCohomology_subsingleton_iff (q : ℕ) :
    Subsingleton ((L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).cohomology q) ↔
      ∀ i : Fin (Nat.card (componentGroup a)),
        Subsingleton ((L.twist (-(i.val : ℤ))).cohomology q) := by
  classical
  constructor
  · intro h i
    let : Subsingleton ((L.pullback (isLocalDiffeomorph_componentBase a).contMDiff).cohomology q) := h
    refine ⟨fun x y ↦ ?_⟩
    let u := (componentTwistedCohomology a L q).symm (Pi.single i x)
    let v := (componentTwistedCohomology a L q).symm (Pi.single i y)
    have huv : u = v := Subsingleton.elim _ _
    have he := congrArg (fun z ↦ componentTwistedCohomology a L q z i) huv
    simpa [u, v] using he
  · intro h
    refine ⟨fun x y ↦ (componentTwistedCohomology a L q).injective ?_⟩
    funext i
    let : Subsingleton ((L.twist (-(i.val : ℤ))).cohomology q) := h i
    exact Subsingleton.elim _ _

end ComplexGeometry.CanonicalRoot
