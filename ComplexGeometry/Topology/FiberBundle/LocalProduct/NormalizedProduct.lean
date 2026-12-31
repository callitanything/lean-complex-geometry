module

public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberProductChart
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Product charts inducing the identity on one fiber
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
  {p : C(X, B)} {U : Set B}

namespace FiberProductChart

/-- The homeomorphism of the model fiber with a fiber in the tube. -/
def fiberEquiv (t : FiberProductChart p U F) (b : U) : F ≃ₜ ↥(p ⁻¹' {b.val}) := by
  have hj (x : ↥(p ⁻¹' {b.val})) : p x.val ∈ U := by
    rw [show p x.val = b.val from x.property]
    exact b.property
  let j : C(↥(p ⁻¹' {b.val}), ↥(p ⁻¹' U)) :=
    ⟨fun x ↦ ⟨x.val, hj x⟩, continuous_subtypeVal.subtype_mk hj⟩
  refine {
    toFun := fun w ↦ ⟨(t.slice b w).val, t.proj_slice b w⟩
    invFun := fun x ↦ t.coord (j x)
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := t.coord.continuous.comp j.continuous }
  · intro w
    exact t.coord_slice b w
  · intro x
    apply Subtype.ext
    change (t.slice b (t.coord (j x))).val = x.val
    exact congrArg Subtype.val (t.slice_coord b (j x) x.property)
  · exact (continuous_subtypeVal.comp (t.slice b).continuous).subtype_mk (t.proj_slice b)

theorem fiberEquiv_apply (t : FiberProductChart p U F) (b : U) (w : F) :
    (t.fiberEquiv b w).val = (t.slice b w).val := by
  rfl

/-- Identify the model with the actual fiber over the chosen point. -/
def normalized (t : FiberProductChart p U F) {b : B} (hb : b ∈ U) :
    FiberProductChart p U ↥(p ⁻¹' {b}) :=
  ⟨t.e.trans ((Homeomorph.refl _).prodCongr (t.fiberEquiv ⟨b, hb⟩)), t.fst⟩

/-- A product chart which is the identity over a given base point. -/
def IsNormalized {b : B} (t : FiberProductChart p U ↥(p ⁻¹' {b})) (hb : b ∈ U) : Prop :=
  ∀ w : ↥(p ⁻¹' {b}), (t.slice ⟨b, hb⟩ w).val = w.val

theorem isNormalized_normalized (t : FiberProductChart p U F) {b : B} (hb : b ∈ U) :
    (t.normalized hb).IsNormalized hb := by
  intro w
  change (t.slice ⟨b, hb⟩ ((t.fiberEquiv ⟨b, hb⟩).symm w)).val = w.val
  rw [← t.fiberEquiv_apply]
  exact congrArg Subtype.val ((t.fiberEquiv ⟨b, hb⟩).apply_symm_apply w)

end FiberProductChart

end ComplexGeometry
