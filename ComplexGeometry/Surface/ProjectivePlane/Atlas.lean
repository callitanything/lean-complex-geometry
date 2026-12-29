module

public import ComplexGeometry.Surface.ProjectivePlane.Charts
public import ComplexGeometry.Manifold.Derivative.LocalInverse

/-!
# Holomorphic changes of coordinates on the projective plane
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.ProjectivePlane

open Projectivization

theorem affine_change (i j : Fin 3) (z : ℂ × ℂ) :
    affine j ((affine i).symm z) = ratios j (normalized i z) := by
  rw [affine_symm,affine_mk]

theorem planeManifold : IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ ProjectivePlane := by
  apply isManifold_of_contDiffOn 𝓘(ℂ,ℂ × ℂ) ∞ ProjectivePlane
  intro e e' he he'
  suffices h : ContDiffOn ℂ ∞ (e.symm.trans e') (e.symm.trans e').source by
    simpa using h
  obtain ⟨i,rfl⟩ : ∃ i, affine i = e := he
  obtain ⟨j,rfl⟩ : ∃ j, affine j = e' := he'
  apply ContDiffOn.congr (f := fun z ↦ ratios j (normalized i z))
  · intro z hz
    have hj : (affine i).symm z ∈ (affine j).source := hz.2
    rw [affine_symm,mem_affine_source] at hj
    have hd (k : Fin 3) : ContDiffAt ℂ ∞ (fun w ↦ normalized i w k / normalized i w j) z :=
      (contDiff_normalized_apply i k).contDiffAt.div
        (contDiff_normalized_apply i j).contDiffAt hj
    exact ((hd _).prodMk (hd _)).contDiffWithinAt
  · exact fun z _ ↦ affine_change i j z

attribute [scoped instance] planeManifold

/-- An affine patch and its inverse, with both directions holomorphic. -/
def affineDiffeomorph (i : Fin 3) :
    PartialDiffeomorph 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ProjectivePlane (ℂ × ℂ) ∞ := by
  have ha : affine i ∈ maximalAtlas 𝓘(ℂ,ℂ × ℂ) ∞ ProjectivePlane :=
    subset_maximalAtlas (affine_mem_atlas i)
  exact
    { toPartialEquiv := (affine i).toPartialEquiv
      open_source := (affine i).open_source
      open_target := (affine i).open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas ha
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas ha }

theorem isLocalDiffeomorphAt_affine (i : Fin 3) {p : ProjectivePlane}
    (hp : p ∈ (affine i).source) :
    IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ (affine i) p :=
  (affineDiffeomorph i).isLocalDiffeomorphAt _ _ _ hp

/-- Each standard inverse chart is holomorphic on the whole affine plane. -/
theorem isLocalDiffeomorph_affine_symm (i : Fin 3) :
    IsLocalDiffeomorph 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ (affine i).symm :=
  fun z ↦ (affineDiffeomorph i).symm.isLocalDiffeomorphAt _ _ _ (show z ∈ univ from trivial)

end ComplexGeometry.ProjectivePlane
