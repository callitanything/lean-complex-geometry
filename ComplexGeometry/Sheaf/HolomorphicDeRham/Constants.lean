module

public import ComplexGeometry.Sheaf.HolomorphicDeRham.Gradient
public import ComplexGeometry.Sheaf.Cohomology.Scalar.Constants
public import ANNS.ChapterII.TransitionExact
public import ComplexGeometry.Sheaf.Constant.Holomorphic.Basic
import ComplexGeometry.Manifold.OneForm.Holomorphic.LocallyConstant

/-!
# The kernel of the differential on holomorphic functions
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicDeRham

open CategoryTheory Opposite Module

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U V : Opens X} {x : X}

open holomorphicGerms

theorem gradient_eq_zero_iff (f : HolomorphicFunction E U) :
    gradient f = 0 ↔ IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  constructor
  · intro hf y
    have h : ∀ᶠ z in 𝓝 y.val, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (holomorphicGerms.extend f) z ∧
        mvfderiv 𝓘(ℂ,E) (holomorphicGerms.extend f) z = 0 := by
      filter_upwards [U.isOpen.eventually_mem y.property] with z hz
      exact ⟨contMDiffAt_extend f hz,congrArg (fun t : sections E U ↦ t.val ⟨z,hz⟩) hf⟩
    have he := eventually_eq_of_mvfderiv_zero h
    rw [← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq y,eventually_map] at he
    filter_upwards [he] with z hz
    change holomorphicGerms.extend f z.val = holomorphicGerms.extend f y.val at hz
    rwa [extend_apply _ z.property,extend_apply _ y.property] at hz
  · intro hf
    apply Subtype.ext
    funext y
    have he : holomorphicGerms.extend f =ᶠ[𝓝 y.val] fun _ ↦ f y := by
      change ∀ᶠ z in 𝓝 y.val, holomorphicGerms.extend f z = f y
      rw [← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq y,eventually_map]
      filter_upwards [hf y] with z hz
      rw [extend_apply _ z.property]
      exact hz
    exact (gradient_congr (E := E) he).trans (mvfderiv_const _)

variable (E X)

abbrev inclusion := constantToHolomorphic E X (AddMonoidHom.id ℂ)

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem compatible_inclusion : SheafScalars.Compatible (SheafScalars.constant X)
    (SheafScalars.ofModule (.unit (holomorphicStructureSheaf E X))) (inclusion E X) := by
  intro z
  ext U s
  rfl

theorem inclusion_d₀ : inclusion E X ≫ d₀ E X = 0 := by
  ext U s
  exact (gradient_eq_zero_iff
    (⟨s.val,contMDiff_of_locallyConstant E (unop U : Opens X) s.property
      (AddMonoidHom.id ℂ)⟩ : HolomorphicFunction E (unop U : Opens X))).mpr s.property

def firstComplex := ShortComplex.mk _ _ (inclusion_d₀ E X)

theorem first_exact : (firstComplex E X).Exact ∧ Mono (inclusion E X) := by
  apply ANNS.ChapterII.Transition.exact_of_sections (firstComplex E X)
  · intro U s t he
    exact Subtype.ext (congrArg (fun g : HolomorphicFunction E (unop U : Opens X) ↦ g.val) he)
  · intro U g hg
    have hc := (gradient_eq_zero_iff (g : HolomorphicFunction E (unop U : Opens X))).mp hg
    exact ⟨⟨_,hc⟩, rfl⟩

end ComplexGeometry.HolomorphicDeRham
