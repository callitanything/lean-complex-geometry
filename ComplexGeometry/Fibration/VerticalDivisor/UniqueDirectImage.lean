module

import ComplexGeometry.Fibration.DirectImage.Adjunction
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
import ComplexGeometry.LineBundle.Tensor.Evaluation
public import ComplexGeometry.Fibration.DirectImage.Map
public import ComplexGeometry.LineBundle.Morphism.Iso

/-!
# The line presenting a direct image is unique with its evaluation

The induced comparison of the Hom lines respects the distinguished
sections, so it remembers more than their Picard classes.
-/

public section

open CategoryTheory Opposite Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E F ι κ : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace B] [ChartedSpace F B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ p)
  {A : LineCocycle F B ι} {K : LineCocycle E M κ}
  {ν : Type*} {C : LineCocycle F B ν}
  {a : (A.pullback hp).Hom K} {c : (C.pullback hp).Hom K}
  (ha : IsIso (directMap hp a)) (hc : IsIso (directMap hp c))

include ha hc

theorem existsUnique_directImage_comparison :
    ∃! e : A.Iso C, c.comp (e.hom.pullback hp) = a := by
  let _ : IsIso (directMap hp a) := ha
  let _ : IsIso (directMap hp c) := hc
  let I : A.moduleSheaf ≅ C.moduleSheaf := (asIso (directMap hp a)) ≪≫ (asIso (directMap hp c)).symm
  let e : A.Iso C := (isoEquivModuleIso A C).symm I
  have he : e.hom.moduleMap = I.hom := by
    have hh := (isoEquivModuleIso A C).apply_symm_apply I
    exact congrArg CategoryTheory.Iso.hom hh
  have hcomp : e.hom.moduleMap ≫ directMap hp c = directMap hp a := by
    rw [he]
    simp [I]
  have heq : c.comp (e.hom.pullback hp) = a := by
    apply (directMapEquiv hp A K).injective
    change directMap hp (c.comp (e.hom.pullback hp)) = directMap hp a
    rw [directMap_comp_pullback]
    exact hcomp
  refine ⟨e, heq, ?_⟩
  intro e' he'
  apply Iso.ext
  apply Hom.moduleMap_injective
  apply (cancel_mono (directMap hp c)).mp
  rw [← directMap_comp_pullback, ← directMap_comp_pullback, he', heq]

theorem exists_directImage_remainder_iso :
    ∃ d : ((A.pullback hp).homLine K).Iso ((C.pullback hp).homLine K),
      d.sectionsEquiv a = c := by
  obtain ⟨e, he, _⟩ := existsUnique_directImage_comparison hp ha hc
  exact ⟨(e.pullback hp).homLineCongr K, (e.pullback hp).homLineCongr_map he⟩

end ComplexGeometry.LineCocycle
