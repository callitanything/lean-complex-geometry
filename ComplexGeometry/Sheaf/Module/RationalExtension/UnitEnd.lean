module

public import ComplexGeometry.Sheaf.Module.Scalar.Basic
public import Oka.LocalImage
public import Mathlib.Geometry.Manifold.Complex

/-!
# Endomorphisms of the structure sheaf on a compact connected manifold
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] [ConnectedSpace X]

set_option backward.isDefEq.respectTransparency false in
theorem exists_eq_scalarEnd_unit (f : SheafOfModules.unit (holomorphicStructureSheaf E X) ⟶
    SheafOfModules.unit (holomorphicStructureSheaf E X)) :
    ∃ c : ℂ, f = scalarEnd _ c := by
  let q : HolomorphicFunction E (⊤ : Opens X) :=
    f.val.app (op ⊤) (1 : HolomorphicFunction E (⊤ : Opens X))
  let j : X → (⊤ : Opens X) := fun p ↦ ⟨p,trivial⟩
  have hj : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ j :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_id
  obtain ⟨c,hc⟩ := (q.contMDiff.comp hj).mdifferentiable
    (by simp) |>.exists_eq_const_of_compactSpace
  refine ⟨c,?_⟩
  ext W
  let V := unop W
  let g : HolomorphicFunction E V := ⟨fun _ ↦ c, contMDiff_const⟩
  have h : Oka.Transfer.action f V (1 : HolomorphicFunction E V) = g := by
    refine (Oka.Transfer.action_res f (le_top : V ≤ ⊤)
      (1 : HolomorphicFunction E (⊤ : Opens X))).trans ?_
    exact ContMDiffMap.ext fun p ↦ congrFun hc p.val
  exact h.trans (mul_one g).symm

end ComplexGeometry
