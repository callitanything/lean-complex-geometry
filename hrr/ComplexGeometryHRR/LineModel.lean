/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in vendor/LICENSE-TauCeti at the repository root.
Authors: The Tau Ceti contributors
-/
/- The model-fiber homeomorphism specializes `totalSpaceModelFiberHomeomorph`
from `TauCeti/Topology/FiberBundle/ModelFiber.lean`, TauCeti commit
8da081f38942c3b2b4930ac863f772106d6ef9d8. -/
module

public import TauCeti.Topology.VectorBundle.EulerClass
public import AtiyahSinger.Topology.ComplexLineChern

@[expose] public section

noncomputable section
open Bundle Module CategoryTheory
namespace IndexInterop

variable {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

def toCoordinates : ℂ ≃L[ℂ] (Fin 1 → ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

@[instance_reducible] def unitTopology : TopologicalSpace (TotalSpace Unit E) :=
  TauCeti.totalSpaceModelFiberInduced ℂ Unit E

local instance : TopologicalSpace (TotalSpace Unit E) := unitTopology E

/-- The model-fiber homeomorphism, specialized to the unit and complex models.
Its topology is the induced topology used by `TauCeti.totalSpaceModelFiberHomeomorph`. -/
def toModel : TotalSpace Unit E ≃ₜ TotalSpace ℂ E :=
  ({ toFun p := TotalSpace.mk' ℂ p.proj p.snd
     invFun p := TotalSpace.mk' Unit p.proj p.snd
     left_inv _ := rfl
     right_inv _ := rfl } : TotalSpace Unit E ≃ TotalSpace ℂ E).toHomeomorphOfIsInducing
       (TauCeti.isInducing_totalSpaceModelFiberInduced ℂ Unit E)

theorem line_finite : AtiyahSinger.ComplexBundle.IsFiniteRank E := by
  constructor
  intro x
  let c := trivializationAt ℂ E x
  let a := c.compHomeomorph (toModel E)
  refine ⟨1, a.transFiberHomeomorph toCoordinates.toHomeomorph,
    FiberBundle.mem_baseSet_trivializationAt' (F := ℂ) (E := E) x, ?_⟩
  intro y hy
  let t := (c.linearEquivAt ℂ y hy).trans toCoordinates.toLinearEquiv
  change IsLinearMap ℂ (fun v ↦ t v)
  exact ⟨t.map_add, t.map_smul⟩

theorem line_rank (x : X) : finrank ℂ (E x) = 1 :=
  ((trivializationAt ℂ E x).linearEquivAt ℂ x
    (FiberBundle.mem_baseSet_trivializationAt' (F := ℂ) (E := E) x)).finrank_eq.trans (finrank_self ℂ)

end IndexInterop
end
