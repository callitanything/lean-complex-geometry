module

public import ComplexGeometry.LineBundle.Section.OnSubset.Basic
import ComplexGeometry.Sheaf.Stalk.StalkSectionGlue
import ComplexGeometry.Divisor.LineBundle.DivisorFrames
import ComplexGeometry.LineBundle.Section.Identity
public import ComplexGeometry.Divisor.LineBundle.InvertibleDivisorModule
import ComplexGeometry.Divisor.LineBundle.DivisorTrivialization
import ComplexGeometry.LineBundle.Stalk.LineStalkScalars

/-!
# Passing from a divisor generator to values on its support
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer holomorphicGerms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {U : Opens M} {x : M}
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

open scoped moduleStalk

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections}

variable (s K) in
/-- Coefficients in the preferred ambient frames, used only on the support. -/
def divisorValue (u : moduleCohomology (divisorModule s K) 0) (x : M) : ℂ :=
  value ((isDivisorGenerator_one K s x).coeff (cohomologyZeroGerm _ x u))

theorem divisorValue_ne_zero_iff (u : moduleCohomology (divisorModule s K) 0)
    (hx : s.val x = 0) :
    divisorValue K s u x ≠ 0 ↔ IsDivisorGenerator s (cohomologyZeroGerm _ x u) :=
  (isDivisorGenerator_one K s x).eval_ne_zero_iff hx _

theorem isSectionAlong_divisorValue (u : moduleCohomology (divisorModule s K) 0) :
    K.IsSectionAlong {x | s.val x = 0} (divisorValue K s u) := by
  intro x _
  obtain ⟨v,hv⟩ := surjective_divisorGerm s K x (cohomologyZeroGerm _ x u)
  obtain ⟨f,hf,U,hx,a,ha,he⟩ := exists_representsCoeff ((K.stalkEquiv x).symm v)
  let b := (divisorProjection s K).val.app (op U) a
  have h0 : sectionFamily (divisorModule s K) b x = cohomologyZeroGerm _ x u := by
    rw [sectionFamily_apply b hx,← hv]
    erw [← moduleStalkMap_germ (divisorProjection s K) hx a,ha]
    rfl
  have hu := (isStalkSectionAt_sectionFamily b hx).eventuallyEq
    (isStalkSectionAt_cohomologyZeroGerm u x) h0
  refine ⟨f,hf,?_⟩
  filter_upwards [U.isOpen.mem_nhds hx,hu] with y hy hu' hz
  have hp : sectionFamily (divisorModule s K) b y =
      divisorGerm s K y (K.stalkEquiv y (moduleGerm K.moduleSheaf hy a)) := by
    rw [sectionFamily_apply b hy]
    erw [← moduleStalkMap_germ (divisorProjection s K) hy a]
    change _ = moduleStalkMap _ _ ((K.stalkEquiv y).symm (K.stalkEquiv y _))
    rw [LinearEquiv.symm_apply_apply]
  rw [coeff, divisorValue,← hu',hp,
    divisorGerm_eq_smul y K s (K.stalkEquiv y (moduleGerm K.moduleSheaf hy a)),
    (isDivisorGenerator_one K s y).value_coeff_smul hz,
    value_stalkEquiv_moduleGerm K hy a]
  exact (he ⟨y,hy⟩).symm

theorem exists_isSectionAlong_of_trivial_divisorModule
    (h : Nonempty (divisorStructureModule s ≅ divisorModule s K)) :
    ∃ w : M → ℂ, K.IsSectionAlong {x | s.val x = 0} w ∧ ∀ x, s.val x = 0 → w x ≠ 0 := by
  obtain ⟨u,hu⟩ := (isDivisorLine_divisorModule K s).trivial_iff.mp h
  exact ⟨_,isSectionAlong_divisorValue u,fun x hx ↦ (divisorValue_ne_zero_iff u hx).mpr (hu x)⟩

theorem trivial_divisorModule_of_isTrivial_restrict
    (hU : ∀ x, s.val x = 0 → x ∈ U) (h : (K.restrict U).IsTrivial) :
    Nonempty (divisorStructureModule s ≅ divisorModule s K) := by
  obtain ⟨v,hv⟩ := h
  have hl := isDivisorLine_divisorModule K s
  have hz : IsClosed {x | s.val x = 0} := isClosed_equal s 0
  obtain ⟨u,hu⟩ := exists_cohomologyZeroGerm_of_supported hz (fun _ hx ↦ hl.subsingleton hx)
    (fun x hx ↦ hU x hx) ((divisorProjection s K).val.app (op U) v)
  refine hl.trivial_iff.mpr ⟨u,fun x ↦ ?_⟩
  by_cases hx : s.val x = 0
  · rw [hu x (hU x hx)]
    exact isDivisorGenerator_projection K s (hU x hx) v (hv _)
  exact hl.isDivisorGenerator_of_unit hx _

end LineCocycle

end ComplexGeometry
