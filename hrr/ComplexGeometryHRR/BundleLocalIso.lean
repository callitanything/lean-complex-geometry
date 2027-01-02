module

public import ComplexGeometryHRR.BundleLocalGluing
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
public import AtiyahSinger.Topology.BundlePullback

@[expose] public section

/-! Compatible local isomorphisms glue to the specified global fiber maps. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger.ComplexBundle Bundle
open scoped Bundle Topology

variable {X : Type} [TopologicalSpace X] {E F : X → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  [TopologicalSpace (TotalSpace Unit E)] [TopologicalSpace (TotalSpace Unit F)]
  [IsFiniteRank E] [IsFiniteRank F] {ι : Type} (U : ι → TopologicalSpace.Opens X)

def isoOfPullbackCover (hU : ∀ x, ∃ i, x ∈ U i)
    (q : ∀ x, E x ≃ₗ[ℂ] F x)
    (l : ∀ i, Iso ((Subtype.val : U i → X) *ᵖ E) ((Subtype.val : U i → X) *ᵖ F))
    (hq : ∀ i (x : U i), (l i).linearEquiv x = q x.val) : Iso E F where
  linearEquiv := q
  continuous_total := continuous_of_pullback_cover U hU (fun x ↦ (q x).toLinearMap)
    (fun i ↦ (l i).toHom) (fun i x ↦ congrArg LinearEquiv.toLinearMap (hq i x))
  continuous_symm := continuous_of_pullback_cover U hU (fun x ↦ (q x).symm.toLinearMap)
    (fun i ↦ (l i).symm.toHom) (fun i x ↦ congrArg (fun z ↦ z.symm.toLinearMap) (hq i x))
