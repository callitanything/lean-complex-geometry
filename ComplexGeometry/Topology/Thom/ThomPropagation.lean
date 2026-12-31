module

public import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion

/-!
# Propagation of the vanishing of a Thom-pair class along the base
-/

public section

open Bundle CategoryTheory AlgebraicTopology TauCeti Module Set Topology

universe u

namespace ComplexGeometry

variable {B : Type u} [TopologicalSpace B]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {k : Type*} [CommRing k] [Linear k (ModuleCat.{u} k)]
  {R M : ModuleCat.{u} k} [Module.Projective k R]

theorem prodThomPair_fiber_eq_of_joined {x y : B} (h : Joined x y)
    (a : (prodThomPair B F).singularCohomology R k M (finrank ℝ F)) :
    TopPair.singularCohomologyMap (prodThomPairFiberMap F x) _ a =
      TopPair.singularCohomologyMap (prodThomPairFiberMap F y) _ a := by
  have := projective_singularHomology_complSingleton R (OpenPartialHomeomorph.refl F)
    (x := (0 : F)) (Set.mem_univ _)
  apply ((TopPair.ofSubset (X := TopCat.of F) {0}ᶜ).singularKronecker_bijective_of_projective_homology
    R M (finrank ℝ F)).1
  rw [TopPair.singularKronecker_naturality, TopPair.singularKronecker_naturality,
    singularHomologyMap_prodThomPairFiberMap_eq_of_joined R F _ rfl h]

variable {E : B → Type u} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E]

omit [FiniteDimensional ℝ F] [Module.Projective k R] in
theorem thomPairOver_fiber_eq_zero_iff
    (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {W : Set B} (hW : W ⊆ e.baseSet) (b : W)
    (a : (thomPairOver F E W).singularCohomology R k M (finrank ℝ F)) :
    TopPair.singularCohomologyMap (fiberThomPairOverMap F E b.property) _ a = 0 ↔
      TopPair.singularCohomologyMap (prodThomPairFiberMap F b) _
        (TopPair.singularCohomologyMap (e.thomPairOverIso ℝ hW).inv _ a) = 0 := by
  rw [← TopPair.singularCohomologyMap_comp_apply,
    e.prodThomPairFiberMap_comp_thomPairOverIso_inv ℝ hW b,
    TopPair.singularCohomologyMap_comp_apply]
  let i := (e.continuousLinearEquivAt ℝ b (hW b.property)).complZeroPairIso
  refine ⟨fun h ↦ by rw [h, map_zero], fun h ↦ ?_⟩
  have h' := congrArg (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
    i.hom (finrank ℝ F)) h
  simpa [← TopPair.singularCohomologyMap_comp_apply, i] using h'

theorem thomPair_fiber_vanish_locallyConstant
    [VectorBundle ℝ F E] [LocallyPathConnectedSpace B]
    (a : (thomPair F E).singularCohomology R k M (finrank ℝ F)) :
    IsLocallyConstant (fun x ↦
      TopPair.singularCohomologyMap (fiberThomPairMap F E x) _ a = 0) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  let e := trivializationAt F E x
  have : e.IsLinear ℝ := inferInstanceAs ((trivializationAt F E x).IsLinear ℝ)
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let r := TopCat.restrictPreimagePairMap (X := TopCat.of (TotalSpace F E))
    (π F E) (zeroSectionCompl F E) e.baseSet
  let u := TopPair.singularCohomologyMap r _ a
  have he (z : e.baseSet) :
      TopPair.singularCohomologyMap (fiberThomPairMap F E z.val) _ a = 0 ↔
        TopPair.singularCohomologyMap (prodThomPairFiberMap F z) _
          (TopPair.singularCohomologyMap (e.thomPairOverIso ℝ Subset.rfl).inv _ u) = 0 := by
    rw [← thomPairOver_fiber_eq_zero_iff]
    simp only [u, r, ← TopPair.singularCohomologyMap_comp_apply,
      fiberThomPairOverMap_comp_restrictPreimagePairMap]
  filter_upwards [(e.open_baseSet.pathComponentIn x).mem_nhds
    (show x ∈ pathComponentIn e.baseSet x from JoinedIn.refl hx)] with y hy
  change JoinedIn e.baseSet x y at hy
  apply propext
  exact (he ⟨y, hy.target_mem⟩).trans
    ((by rw [prodThomPair_fiber_eq_of_joined hy.joined_subtype] :
      _ ↔ _).trans (he ⟨x, hx⟩).symm)

end ComplexGeometry
