module

import ComplexGeometry.Curve.Point.RestrictionImmersion
import ComplexGeometry.Curve.Degree.DegreeOneGenus
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorCurveDegree
import ComplexGeometry.Curve.Degree.DegreeOneZero
import ComplexGeometry.Curve.Point.Evaluation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Two independent restrictions in degree one give a smooth rational image
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer holomorphicGerms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {U V : Opens M} {x : M}
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

open scoped moduleStalk

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ} {s : L.sections}

namespace DivisorFrames

variable (F : DivisorFrames s A)
  {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]
  {p : Y → M} (hp : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ p) (hz : ∀ y, s.val (p y) = 0)
  {u : moduleCohomology A 0} {b : Y}
  [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  (hi : Injective (F.pullbackSections hp hz)) (hd : F.degreeOnCurve hp hz = 1)

open Module
open scoped RiemannSphere

include hi hd

theorem exists_point_restriction (h : 1 < finrank ℂ (moduleCohomology A 0)) (b : Y) :
    ∃ v : moduleCohomology A 0, IsPointSection (F.pullbackSections hp hz v) b := by
  let ev := ((F.pullback hp hz).evaluate b).comp (F.pullbackSections hp hz)
  have hk : ¬ ∀ v : moduleCohomology A 0, ev v = 0 → v = 0 := by
    intro he
    have hi' : Injective ev := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr he)
    exact h.not_ge (by simpa using LinearMap.finrank_le_finrank_of_injective hi')
  push Not at hk
  obtain ⟨v,hv,hn⟩ := hk
  exact ⟨v,isPointSection_of_degree_one hd (fun he ↦ hn (hi (he.trans (map_zero _).symm))) hv⟩

theorem exists_embeddedRationalCurve_of_degree_one [T2Space M]
    (h : 1 < finrank ℂ (moduleCohomology A 0)) :
    ∃ j : RiemannSphere → M, IsEmbeddedRationalCurve E j ∧ range j = range p := by
  let := (F.pullback hp hz).finiteDimensional_sections
  have hg := h.trans_le (LinearMap.finrank_le_finrank_of_injective hi)
  obtain ⟨φ⟩ := sphere_of_degree_one hd hg
  have hinj : Injective p := by
    intro x y he
    obtain ⟨_,hv⟩ := F.exists_point_restriction hp hz hi hd h y
    exact F.unique_fiber_of_pointSection hp hz hv x he
  refine ⟨p ∘ φ.symm,⟨hp.comp φ.symm.contMDiff,
    (hp.continuous.isClosedEmbedding hinj).isEmbedding.comp φ.symm.toHomeomorph.isEmbedding,?_⟩,?_⟩
  · intro z
    obtain ⟨_,hv⟩ := F.exists_point_restriction hp hz hi hd h (φ.symm z)
    rw [mfderiv_comp z ((hp _).mdifferentiableAt (by simp))
      ((φ.symm.contMDiff _).mdifferentiableAt (by simp)),
      ← Diffeomorph.mfderivToContinuousLinearEquiv_coe (x := z) φ.symm (by simp)]
    exact (F.injective_mfderiv_of_pointSection hp hz hv).comp
      (φ.symm.mfderivToContinuousLinearEquiv (by simp) z).injective
  · rw [Set.range_comp,show range φ.symm = univ from φ.symm.surjective.range_eq,image_univ]

end DivisorFrames

end LineCocycle

end ComplexGeometry
