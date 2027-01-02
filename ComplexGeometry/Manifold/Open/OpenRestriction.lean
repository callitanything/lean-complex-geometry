module

import ComplexGeometry.Manifold.Covering.Lift.LocalLift
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Open inclusions and restrictions of local diffeomorphisms
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {𝕜 E M N P : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace E N] [TopologicalSpace P] [ChartedSpace E P]

theorem isLocalDiffeomorph_comp {f : M → N} {g : N → P}
    (hg : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ g)
    (hf : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ f) :
    IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (g ∘ f) := by
  intro x
  exact (hf x).comp 𝓘(𝕜, E) P (hg (f x))

theorem isLocalDiffeomorph_subtypeVal (U : Opens M) :
    IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (Subtype.val : U → M) := by
  intro x
  let e := U.openPartialHomeomorphSubtypeCoe ⟨x⟩
  let d : PartialDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) U M ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := contMDiff_subtypeVal.contMDiffOn
      contMDiffOn_invFun := by
        intro y hy
        apply (ContMDiffWithinAt.subtypeVal_comp_iff U e.symm e.target y).mp
        apply ContMDiffWithinAt.congr (contMDiffWithinAt_id)
        · intro z hz
          exact e.right_inv hz
        · exact e.right_inv hy }
  exact d.isLocalDiffeomorphAt _ _ _ (by simp [d, e])

theorem isLocalDiffeomorph_inclusion {U V : Opens M} (h : U ≤ V) :
    IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (Opens.inclusion h) := by
  apply isLocalDiffeomorph_of_lift (isLocalDiffeomorph_subtypeVal V)
    (isLocalDiffeomorph_subtypeVal U)
  · exact continuous_inclusion h
  · rfl

theorem isLocalDiffeomorph_openRestrict {f : M → N}
    (hf : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ f)
    {U : Opens M} {V : Opens N} (h : MapsTo f (U : Set M) (V : Set N)) :
    IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (fun x : U ↦ (⟨f x, h x.2⟩ : V)) := by
  apply isLocalDiffeomorph_of_lift (isLocalDiffeomorph_subtypeVal V)
    (isLocalDiffeomorph_comp hf (isLocalDiffeomorph_subtypeVal U))
  · exact (hf.contMDiff.continuous.comp continuous_subtypeVal).subtype_mk _
  · rfl

end ComplexGeometry
