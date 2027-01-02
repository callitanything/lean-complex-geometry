module

import ComplexGeometry.Sheaf.Module.Frame.FrameCoefficient
public import ComplexGeometry.Sheaf.Cohomology.CohomologyZero
public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame

/-!
# A global frame on a compact connected base
-/

public section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X] [CompactSpace X] [ConnectedSpace X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {s : moduleCohomology N 0}

set_option backward.isDefEq.respectTransparency false in
theorem IsFrame.exists_smul_eq
    (h : IsFrame N (U := ⊤) (moduleCohomologyZero N s)) (t : moduleCohomology N 0) :
    ∃ c : ℂ, c • s = t := by
  let q := h.coeff (le_refl ⊤) (moduleCohomologyZero N t)
  let j : X → (⊤ : Opens X) := fun x ↦ ⟨x, trivial⟩
  have hj : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ j := by
    apply (ContMDiff.subtypeVal_comp_iff _ _).mp
    exact contMDiff_id
  obtain ⟨c, hc⟩ := (q.contMDiff.comp hj).mdifferentiable (by simp) |>.exists_eq_const_of_compactSpace
  have hq : q = (⟨fun _ ↦ c, contMDiff_const⟩ : HolomorphicFunction E (⊤ : Opens X)) := by
    ext x
    exact congrFun hc x.val
  refine ⟨c, (moduleCohomologyZero N).injective ?_⟩
  rw [moduleCohomologyZero_smul, scalarEnd_app]
  have hq' := h.coeff_smul_frame (le_refl ⊤) (moduleCohomologyZero N t)
  change q • HolomorphicModule.restrict N le_rfl (moduleCohomologyZero N s) = _ at hq'
  rw [restrict_self] at hq'
  simpa only [hq] using hq'

set_option backward.isDefEq.respectTransparency false in
theorem IsFrame.finrank_eq_one (h : IsFrame N (U := ⊤) (moduleCohomologyZero N s)) :
    Module.finrank ℂ (moduleCohomology N 0) = 1 := by
  have hs : s ≠ 0 := by
    intro hz
    have hc := h.coeff_frame (le_refl ⊤)
    change h.coeff (le_refl ⊤) (HolomorphicModule.restrict N le_rfl (moduleCohomologyZero N s)) = 1 at hc
    rw [restrict_self] at hc
    have hs0 : (show onOpen N ⊤ from moduleCohomologyZero N s) = 0 := by
      rw [hz, map_zero]
    have heq : (0 : HolomorphicFunction E (⊤ : Opens X)) = 1 := by
      calc
        0 = h.coeff (le_refl ⊤) (moduleCohomologyZero N s) := by
          simpa only [map_zero] using (congrArg (h.coeff (le_refl ⊤)) hs0).symm
        _ = 1 := hc
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have he := congrArg (fun g : HolomorphicFunction E (⊤ : Opens X) ↦ g ⟨x, trivial⟩) heq
    simp at he
  exact (finrank_eq_one_iff_of_ne_zero' _ hs).mpr h.exists_smul_eq

end HolomorphicModule

end ComplexGeometry
