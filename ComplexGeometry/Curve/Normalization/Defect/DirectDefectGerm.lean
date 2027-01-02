module

import ComplexGeometry.Fibration.DirectImage.Frame.DirectSectionGerm
import ComplexGeometry.Sheaf.Stalk.StalkIsomorphism
import ComplexGeometry.Sheaf.Stalk.StalkSection
public import ComplexGeometry.Fibration.DirectImage.Frame.DirectStalkCoefficients
public import ComplexGeometry.Sheaf.Support.FiniteSupport
import ComplexGeometry.Sheaf.Stalk.StalkExact

/-!
# Lifting a section of a finite direct image quotient
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits LineCocycle holomorphicGerms

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ B]
  {κ : Type*} (K : LineCocycle E M κ) [T2Space B]
  (hc : IsClosedMap i) (hf : ∀ z, (i ⁻¹' {z}).Finite)

namespace LineCocycle

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem exists_direct_image_of_section (t : (K.pullback hi).sections) :
    ∃ v : moduleCohomology ((holomorphicPushforward hi).obj (K.pullback hi).moduleSheaf) 0,
      ∀ z, ∀ b : ↥(i ⁻¹' {z}), K.directStalkCoeffEquiv hi hc (hf z)
        (cohomologyZeroGerm _ z v) b = sectionGerm t b.val := by
  let A := (K.pullback hi).moduleSheaf
  let g := moduleCohomologyZero ((holomorphicPushforward hi).obj A)
  let w := (K.pullback hi).sectionsTopEquiv t
  refine ⟨g.symm w,fun z b ↦ ?_⟩
  have he : i b.val = z := b.property
  refine (congrArg ((K.pullback hi).stalkEquiv b.val)
    (directStalkComponent_germ hi A he (Opens.mem_top z) (g (g.symm w)))).trans ?_
  erw [g.apply_symm_apply]
  exact (K.pullback hi).stalkEquiv_global t b.val

theorem projection_eq_of_mem_range {x : M}
    (v w : moduleStalk ((holomorphicPushforward hi).obj (K.pullback hi).moduleSheaf) x)
    (h : K.directStalkCoeffEquiv hi hc (hf x) v - K.directStalkCoeffEquiv hi hc (hf x) w ∈
      Set.range (fiberPullback hi x)) :
    moduleStalkMap x (cokernel.π (K.pullbackUnit hi)) v =
      moduleStalkMap x (cokernel.π (K.pullbackUnit hi)) w := by
  obtain ⟨u,hu⟩ := h
  rw [← sub_eq_zero, ← map_sub, exact_cokernel_moduleStalkMap]
  refine ⟨(K.stalkEquiv x).symm u,(K.directStalkCoeffEquiv hi hc (hf x)).injective ?_⟩
  rw [K.directStalkCoeffEquiv_pullbackUnit,LinearEquiv.apply_symm_apply,hu,map_sub]

include hc hf in
theorem surjective_pullbackQuotient_of_germs
    (hg : ∀ u : ∀ x : M, ∀ b : ↥(i ⁻¹' {x}), holomorphicGerms F b.val,
      ∃ t : (K.pullback hi).sections, ∀ x,
        (fun a : ↥(i ⁻¹' {x}) ↦ sectionGerm t a.val - u x a) ∈ Set.range (fiberPullback hi x)) :
    Surjective (moduleCohomologyMap 0 (cokernel.π (K.pullbackUnit hi))) := by
  let q := cokernel.π (K.pullbackUnit hi)
  let e := fun x ↦ K.directStalkCoeffEquiv hi hc (hf x)
  intro a
  choose w hw using fun x ↦ surjective_moduleStalkMap x q (cohomologyZeroGerm _ x a)
  obtain ⟨t,ht⟩ := hg fun x ↦ e x (w x)
  obtain ⟨v,hv⟩ := K.exists_direct_image_of_section hi hc hf t
  refine ⟨v,ext_cohomologyZeroGerm fun x ↦ ?_⟩
  rw [cohomologyZeroGerm_naturality,← hw x]
  apply K.projection_eq_of_mem_range hi hc hf
  convert ht x using 1
  funext y
  exact congrArg (· - e x (w x) y) (hv x y)

end LineCocycle

end ComplexGeometry
