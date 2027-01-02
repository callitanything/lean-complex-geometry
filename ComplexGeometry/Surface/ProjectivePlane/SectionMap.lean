module

import ComplexGeometry.Surface.ProjectivePlane.BijectiveRatios
public import ComplexGeometry.Surface.ProjectivePlane.ThreeSections
import ComplexGeometry.Manifold.Covering.Lift.LocalLift
public import ComplexGeometry.Surface.ProjectivePlane.SectionBasis
import ComplexGeometry.Surface.ProjectivePlane.AffineRatios
import ComplexGeometry.Surface.ProjectivePlane.Atlas

/-!
# A net of degree one gives a bijective local biholomorphism
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module ProjectivePlane

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι}

variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (b : Basis (Fin 3) ℂ H.sections)

include hu hp

theorem bijective_threeSectionMap :
    Bijective (threeSectionMap b (basis_values_ne_zero hu hp b)) := by
  let h := basis_values_ne_zero hu hp b
  constructor
  · intro x y he
    obtain ⟨i,hx⟩ := exists_mem_patch (threeSectionMap b h x)
    have hy := (threeSectionMap_mem_affine b h i y).mp (he ▸ hx)
    apply (bijOn_sectionRatios hu hp b i).injOn
      ((threeSectionMap_mem_affine b h i x).mp hx) hy
    exact (affine_threeSectionMap b h i x).symm.trans
      ((congrArg (affine i) he).trans (affine_threeSectionMap b h i y))
  · intro p
    obtain ⟨i,hp'⟩ := exists_mem_patch p
    obtain ⟨x,hx,he⟩ := (bijOn_sectionRatios hu hp b i).surjOn (mem_univ (affine i p))
    exact ⟨x,(affine i).injOn ((threeSectionMap_mem_affine b h i x).mpr hx) hp'
      ((affine_threeSectionMap b h i x).trans he)⟩

theorem isLocalDiffeomorph_threeSectionMap :
    IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ (threeSectionMap b (basis_values_ne_zero hu hp b)) := by
  intro x
  let h := basis_values_ne_zero hu hp b
  obtain ⟨i,hi⟩ := exists_mem_patch (threeSectionMap b h x)
  have hx := (threeSectionMap_mem_affine b h i x).mp hi
  have hd := isLocalDiffeomorphAt_section_ratios hu hp b (i.ne_succAbove 0)
    (i.ne_succAbove 1) (other_indices_ne i) hx
  exact localDiffeomorphAt_congr_models
    (hd.comp _ _ (isLocalDiffeomorph_affine_symm i _)) (threeSectionMap_in_patch b h i hx)

/-- The biholomorphism associated to a basis of the complete system. -/
def planeEquiv : M ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane where
  toEquiv := Equiv.ofBijective _ (bijective_threeSectionMap hu hp b)
  contMDiff_toFun := (isLocalDiffeomorph_threeSectionMap hu hp b).contMDiff
  contMDiff_invFun := by
    let e := Equiv.ofBijective _ (bijective_threeSectionMap hu hp b)
    change ContMDiff _ _ ∞ e.symm
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    have h : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ e x :=
      isLocalDiffeomorph_threeSectionMap hu hp b x
    apply h.contMDiffAt_localInverse.congr_of_eventuallyEq
    filter_upwards [h.localInverse_eventuallyEq_right] with z hz
    exact e.injective ((e.apply_symm_apply z).trans hz.symm)

theorem planeEquiv_apply (x : M) :
    planeEquiv hu hp b x = Projectivization.mk ℂ (fun j ↦ (b j).val x)
      (basis_values_ne_zero hu hp b x) := rfl

end ComplexGeometry.LineCocycle
