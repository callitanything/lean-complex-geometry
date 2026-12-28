module

public import TauCeti.Topology.VectorBundle.Subbundle
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv

/-!
# Euler classes of complex subbundles

The ambient total space suffices to check continuity of an isomorphism
into the subbundle. This keeps the auxiliary frame atlas out of the
pullback formula.
-/

@[expose] public noncomputable section

open Bundle Module TauCeti

universe u

namespace ComplexGeometry

variable {B : Type u} [TopologicalSpace B]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : B → Type u} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, Module ℂ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E]
  {r : ℕ} {V : ∀ b, Submodule ℂ (E b)}
  (hV : HasLocalSubbundleFrames F (Fin (r + 1)) V)

/-- The Euler class of the underlying oriented real subbundle. -/
def subbundleEuler :
    (TopCat.of B).singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{u} ℤ)) (2 * r + 2) :=
  letI := subbundleTopology F (F' := ULift.{u} (Fin (r + 1)) → ℂ) V
  letI := (hV.of_equiv (Equiv.ulift.{u}).symm).fiberBundle
  letI := (hV.of_equiv (Equiv.ulift.{u}).symm).vectorBundle
  complexEulerClass (ULift.{u} (Fin (r + 1)) → ℂ) (fun b ↦ V b) (by simp)

variable {X : Type u} [TopologicalSpace X]
  {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  [IsScalarTower ℝ ℂ G] [FiniteDimensional ℂ G]
  {W : X → Type u} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, TopologicalSpace (W x)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℂ G W]

theorem subbundleEuler_pullback (hG : finrank ℂ G = r + 1)
    (g : C(X,B)) (φ : ∀ x, W x ≃L[ℂ] V (g x))
    (hφ : Continuous fun w : TotalSpace G W ↦
      TotalSpace.mk' F (g w.proj) (E := E) (φ w.proj w.snd : E (g w.proj))) :
    complexEulerClass G W hG =
      TopCat.singularCohomologyMap (TopCat.ofHom g) (2 * r + 2) (subbundleEuler hV) := by
  let := subbundleTopology F (F' := ULift.{u} (Fin (r + 1)) → ℂ) V
  let := (hV.of_equiv (Equiv.ulift.{u}).symm).fiberBundle
  let := (hV.of_equiv (Equiv.ulift.{u}).symm).vectorBundle
  exact complexEulerClass_eq_singularCohomologyMap_of_fiberwise
    (F := ULift.{u} (Fin (r + 1)) → ℂ) (E := fun b ↦ V b) (by simp) hG (g := g) (φ := φ)
    ((isEmbedding_totalSpace_subbundle F _ V).continuous_iff.mpr hφ)

end ComplexGeometry
