module

public import ComplexGeometry.Topology.EulerClass.CovectorDescent
public import ComplexGeometry.Topology.EulerClass.SubbundleEuler
public import TauCeti.Topology.VectorBundle.ConstantRank

/-!
# Descent of the Euler class of the universal hyperplane

For a complex bundle of rank r + 2, take the kernel of evaluation on
the punctured dual. Its integral Euler class descends uniquely to the
base. This construction needs no presentation of the cohomology ring
of a projective bundle.
-/

@[expose] public noncomputable section

open Bundle FiberBundle Module TauCeti

universe u

namespace ComplexGeometry

variable {B : Type u} [TopologicalSpace B]
  (F : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (E : B → Type u) [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, Module ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E]
  [FiniteDimensional ℂ F] {r : ℕ} (hd : finrank ℂ F = r + 2)

namespace PuncturedDual

/-- The hyperplane in the original fibre killed by a nonzero covector. -/
def hyperplane (z : PuncturedDual F E) : Submodule ℂ (((proj F E) *ᵖ E) z) :=
  (eval F E z).ker

omit [∀ b, IsScalarTower ℝ ℂ (E b)] [∀ b, Module ℝ (E b)] in
include hd in
theorem hyperplane_frames :
    HasLocalSubbundleFrames F (Fin (r + 1)) (hyperplane F E) := by
  have h := hasLocalSubbundleFrames_ker_of_surjective (continuous_eval F E) (surjective_eval F E)
  rw [hd, finrank_self] at h
  exact h

/-- The map to the punctured dual given by a continuous nonzero covector. -/
def lift {X : Type u} [TopologicalSpace X]
    (f : C(X,B)) (a : ∀ x, E (f x) →L[ℂ] Trivial B ℂ (f x))
    (ha : Continuous fun x ↦ TotalSpace.mk' (F →L[ℂ] ℂ)
      (E := fun b ↦ E b →L[ℂ] Trivial B ℂ b) (f x) (a x)) (hne : ∀ x, a x ≠ 0) :
    C(X,PuncturedDual F E) :=
  ⟨fun x ↦ ⟨⟨f x, a x⟩, mem_zeroSectionCompl.mpr (hne x)⟩,
    ha.subtype_mk _⟩

end PuncturedDual

open PuncturedDual

/-- The unique class which pulls back to the Euler class of the universal
hyperplane subbundle on the punctured dual. -/
def hyperplaneEuler :
    (TopCat.of B).singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{u} ℤ)) (2 * r + 2) :=
  (pullbackEquiv F E hd).symm (subbundleEuler (hyperplane_frames F E hd))

theorem hyperplaneEuler_spec :
    TopCat.singularCohomologyMap (TopCat.ofHom (proj F E)) (2 * r + 2) (hyperplaneEuler F E hd) =
      subbundleEuler (hyperplane_frames F E hd) := by
  rw [← pullbackEquiv_apply F E hd, hyperplaneEuler, LinearEquiv.apply_symm_apply]

theorem hyperplaneEuler_unique
    (c : (TopCat.of B).singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{u} ℤ)) (2 * r + 2))
    (h : TopCat.singularCohomologyMap (TopCat.ofHom (proj F E)) (2 * r + 2) c =
      subbundleEuler (hyperplane_frames F E hd)) : c = hyperplaneEuler F E hd := by
  apply (pullbackEquiv F E hd).injective
  rw [pullbackEquiv_apply, h, pullbackEquiv_apply, hyperplaneEuler_spec]

variable {X : Type u} [TopologicalSpace X]
  {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  [IsScalarTower ℝ ℂ G] [FiniteDimensional ℂ G]
  {W : X → Type u} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, TopologicalSpace (W x)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℂ G W]

/-- If a family of hyperplanes is given by one nonzero covector along
a map, its Euler class is the restriction of the descended class. -/
theorem hyperplaneEuler_pullback (hG : finrank ℂ G = r + 1)
    (f : C(X,B)) (a : ∀ x, E (f x) →L[ℂ] Trivial B ℂ (f x))
    (ha : Continuous fun x ↦ TotalSpace.mk' (F →L[ℂ] ℂ)
      (E := fun b ↦ E b →L[ℂ] Trivial B ℂ b) (f x) (a x)) (hne : ∀ x, a x ≠ 0)
    (φ : ∀ x, W x ≃L[ℂ] (a x).ker)
    (hφ : Continuous fun w : TotalSpace G W ↦
      TotalSpace.mk' F (f w.proj) (E := E) (φ w.proj w.snd : E (f w.proj))) :
    complexEulerClass G W hG =
      TopCat.singularCohomologyMap (TopCat.ofHom f) (2 * r + 2) (hyperplaneEuler F E hd) := by
  let g := PuncturedDual.lift F E f a ha hne
  rw [hyperplaneEuler, pullback_descent F E hd f g (fun _ ↦ rfl)]
  apply subbundleEuler_pullback (hyperplane_frames F E hd) hG g
    (fun x ↦ (φ x : W x ≃L[ℂ] hyperplane F E (g x)))
  exact (inducing_pullbackTotalSpaceEmbedding F E (proj F E)).continuous_iff.mpr
    ((g.continuous.comp (FiberBundle.continuous_proj G W)).prodMk hφ)

end ComplexGeometry
