module

public import ComplexGeometry.Topology.Covering.Quotient.QuotientPullback
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.TubeHomeomorph
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# A covering which is universal on the fibers of a local product

Pull back the chosen covering of the model fiber by the second
coordinate of a topological trivialization.
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

variable {M X T B : Type*} [TopologicalSpace M] [TopologicalSpace X]
  [TopologicalSpace T] [TopologicalSpace B] {q : T → X}
  (e : M ≃ₜ B × X) (hq : Continuous q)

def pullbackProductHomeomorph :
    {z : T × M // q z.1 = (e z.2).2} ≃ₜ B × T where
  toFun z := ((e z.val.2).1,z.val.1)
  invFun y := ⟨(y.2,e.symm (y.1,q y.2)),(congrArg Prod.snd (e.apply_symm_apply (y.1,q y.2))).symm⟩
  left_inv z := Subtype.ext (Prod.ext rfl
    ((congrArg e.symm (show ((e z.val.2).1,q z.val.1) = e z.val.2 from
      Prod.ext rfl z.property)).trans (e.symm_apply_apply z.val.2)))
  right_inv y := by
    have h := congrArg Prod.fst (e.apply_symm_apply (y.1,q y.2))
    exact Prod.ext h rfl
  continuous_toFun := (e.continuous.comp continuous_subtypeVal.snd).fst.prodMk continuous_subtypeVal.fst
  continuous_invFun := (continuous_snd.prodMk
    (e.symm.continuous.comp (continuous_fst.prodMk (hq.comp continuous_snd)))).subtype_mk _

include hq in
theorem simplyConnected_pullback_fibers [SimplyConnectedSpace T]
    {π : M → B} (he : ∀ x, (e x).1 = π x) (b : B) :
    let p := fun z : {z : T × M // q z.1 = (e z.2).2} ↦ z.val.2
    SimplyConnectedSpace (p ⁻¹' (π ⁻¹' {b})) := by
  intro p
  let h := fiberHomeomorphOfProduct (p := π ∘ p) (pullbackProductHomeomorph e hq)
    (fun z ↦ he z.val.2) b
  exact h.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance

end ComplexGeometry
