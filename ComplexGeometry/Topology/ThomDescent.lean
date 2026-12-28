module

public import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion
public import TauCeti.Topology.VectorBundle.EulerClass

/-!
# Cohomology of the complement of the zero section in low degrees

Exactness for the Thom pair gives descent in every degree strictly below
the dimension of the fibre sphere. No orientation or finiteness of the
base is needed.
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Module TauCeti

universe u

namespace ComplexGeometry

variable {B : Type u} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type u} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {k : Type*} [CommRing k] [Linear k (ModuleCat.{u} k)]
  (R M : ModuleCat.{u} k) [Module.Projective k R] {n : ℕ}

theorem bijective_puncturedBundle_pullback (hn : n + 1 < finrank ℝ F) :
    Function.Bijective (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (zeroSectionComplProjHom F E) n) := by
  refine ⟨injective_singularCohomologyMap_zeroSectionComplProjHom R M
    (Nat.lt_of_succ_lt hn), fun x ↦ ?_⟩
  apply (exact_singularCohomologyMap_zeroSectionComplProjHom_singularCohomologyδ
    R k M F E n (n + 1) rfl x).mp
  exact (ModuleCat.isZero_iff_subsingleton.mp
    (isZero_singularCohomology_thomPair (E := E) R M hn)).elim _ _

variable (E) in
/-- Inverse to descent along the projection away from the zero section. -/
def puncturedBundleEquiv (hn : n + 1 < finrank ℝ F) :
    (TopCat.of B).singularCohomology R k M n ≃ₗ[k]
      (TopCat.of (zeroSectionCompl F E)).singularCohomology R k M n :=
  LinearEquiv.ofBijective
    (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
      (zeroSectionComplProjHom F E) n).hom
    (bijective_puncturedBundle_pullback R M hn)

@[simp]
theorem puncturedBundleEquiv_apply (hn : n + 1 < finrank ℝ F)
    (x : (TopCat.of B).singularCohomology R k M n) :
    puncturedBundleEquiv E R M hn x =
      TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (TopCat.ofHom (zeroSectionComplProj F E)) n x := by
  have h : zeroSectionComplProjHom F E =
      TopCat.ofHom (zeroSectionComplProj F E) :=
    TopCat.ext fun v ↦ zeroSectionComplProjHom_apply F E v
  rw [← h]
  rfl

end ComplexGeometry
