module

import ComplexGeometry.Manifold.Topology.RegularOrientation
import ComplexGeometry.Manifold.Open.OpenRestriction
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
public import ComplexGeometry.Manifold.Topology.ComplexDuality
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Local index at a regular point of a map between complex surfaces
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.Singular

open TauCeti Topology CategoryTheory AlgebraicTopology Module

open scoped TauCeti.ComplexManifold

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  [T2Space X] [T2Space Y] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  (hE : finrank ℂ E = 2) (hF : finrank ℂ F = 2) (f : C(X,Y))

theorem complexOrientation_on_open (U : Opens X) (x : U) :
    (U.isOpen.isOpenEmbedding_subtypeVal.localOrientationEquiv x 4).symm
      (complexFundamentalOrientation X (r := 1) hE x.val) =
    complexFundamentalOrientation U (r := 1) hE x := by
  have hi := isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := E) U x
  let j : C(U,X) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hj : j ⁻¹' {j x} ⊆ {x} := fun _ h ↦ Subtype.ext h
  apply (U.isOpen.isOpenEmbedding_subtypeVal.localOrientationEquiv x 4).injective
  rw [Equiv.apply_symm_apply]
  symm
  apply Subtype.ext
  rw [IsOpenEmbedding.coe_localOrientationEquiv, localHomologyIsoOfIsOpenEmbedding_hom]
  exact map_complexOrientation_of_regular hE hE j hj hi.contMDiffAt
    (hi.mfderivToContinuousLinearEquiv (by simp)).bijective

/-- The point is isolated in its fiber inside the specified open set.
The rest of that fiber may contain critical points or have positive dimension. -/
theorem localIndex_of_regular_on_open {U : Opens X} {x : X} (hx : x ∈ U)
    (hu : ∀ z ∈ U, f z = f x → z = x)
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f x)
    (hd : Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)) :
    (complexFundamentalOrientation X (r := 1) hE).localIndex
      (complexFundamentalOrientation Y (r := 1) hF) f x = 1 := by
  let a : U := ⟨x,hx⟩
  have hi := isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := E) U a
  have hi' := hi.contMDiffAt.mdifferentiableAt (by simp)
  let g : C(U,Y) := f.restrict (U : Set X)
  have hh : Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) g a) := by
    change Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) (f ∘ (Subtype.val : U → X)) a)
    rw [mfderiv_comp a (hf.mdifferentiableAt (by simp)) hi']
    exact hd.comp (hi.mfderivToContinuousLinearEquiv (by simp)).bijective
  have hz : g ⁻¹' {g a} ⊆ {a} :=
    fun z h ↦ Subtype.ext (hu _ z.property h)
  rw [HomologicalOrientation.localIndex_eq_iff _ _ (real_dimension_of_complex (r := 1) hF)
    f rfl U.isOpen hx hu,one_smul,complexOrientation_on_open hE U a]
  exact map_complexOrientation_of_regular hE hF g hz
    (hf.comp (f := (Subtype.val : U → X)) a hi.contMDiffAt) hh

end ComplexGeometry.Singular
