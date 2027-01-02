module

public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
public import ComplexGeometry.Divisor.NormalBundle.NormalLineIso
public import ComplexGeometry.LineBundle.Tensor.Local
public import ComplexGeometry.Divisor.Hypersurface.ImmersionAdjunction
public import ComplexGeometry.Divisor.NormalBundle.NormalLine
import ComplexGeometry.Fibration.RegularFiber.FiberDifferential

/-!
# The normal line of a transverse section

The differential of a section along an immersed hypersurface contained in
its zero locus is a normal projection as soon as it is surjective there.
-/

@[expose] public noncomputable section

open Function Module Filter IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι} (s : L.sections)
variable {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace F X] {i : X → M}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i) (hzero : ∀ x, s.val (i x) = 0)

omit [TopologicalSpace X] in
include hzero in
theorem coeff_zero_along (j : ι) (x : X) : L.coeff s.val j (i x) = 0 := by
  rw [coeff,hzero,mul_zero]

include hi hzero in
theorem sectionDifferential_comp_eq_zero (x : X) :
    (sectionDifferential s (i x)).comp (modelDifferential F E i x) = 0 := by
  let j := L.indexAt (i x)
  have he : L.coeff s.val j ∘ i = fun _ ↦ 0 := funext (coeff_zero_along s hzero j)
  have h := mfderiv_comp x
    ((L.mem_sections_iff_at_index.mp s.property (i x)).mdifferentiableAt (by simp))
    (hi.contMDiffAt.mdifferentiableAt (by simp))
  rw [he,mfderiv_const] at h
  exact congrArg ContinuousLinearMap.toLinearMap h.symm

variable [IsManifold 𝓘(ℂ,E) ∞ M]

include hi hzero in
theorem contMDiffAt_sectionDifferential_along (a : X) (v : E) :
    ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ) ∞
      (fun x ↦ normalChart (L.pullback hi) i (sectionDifferential s ∘ i) a x v) a := by
  let j := L.indexAt (i a)
  have h := contMDiffAt_chartDifferential (L.mem_sections_iff_at_index.mp s.property (i a)) v
  apply (h.comp a hi.contMDiffAt).congr_of_eventuallyEq
  filter_upwards [hi.continuous.continuousAt.eventually
    ((L.domain j).isOpen.mem_nhds (L.mem_domain (i a))),
    hi.continuous.continuousAt.eventually
    ((chartAt E (i a)).open_source.mem_nhds (mem_chart_source E (i a)))] with x hx hx'
  change normalChart _ _ _ _ _ _ =
    chartDifferential E ℂ (L.coeff s.val j) (i a) (i x) v
  rw [chartDifferential_along_fiber (coeff_zero_along s hzero j) hx',
    sectionDifferential_change s (hzero x) hx]
  rfl

variable [FiniteDimensional ℂ F] [FiniteDimensional ℂ E]
  (e : E ≃ₗ[ℂ] F × ℂ) (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x))
  (hreg : ∀ x, Surjective (sectionDifferential s (i x)))

/-- The line of a transverse equation presents the tangent quotient. -/
def normalProjectionOfSection : NormalProjection E i (L.pullback hi) where
  project := sectionDifferential s ∘ i
  surjective := hreg
  ker x := by
    let u := modelDifferential F E i x
    let p := sectionDifferential s (i x)
    change p.ker = u.range
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact LinearMap.range_le_ker_iff.mpr (sectionDifferential_comp_eq_zero s hi hzero x)
    · have hd := p.finrank_range_add_finrank_ker
      have hs : Surjective p := hreg x
      have hu : Injective u := hinj x
      rw [LinearMap.range_eq_top.mpr hs,finrank_top,e.finrank_eq,finrank_prod] at hd
      rw [LinearMap.finrank_range_of_inj hu]
      omega
  regular := contMDiffAt_sectionDifferential_along s hi hzero

variable [IsManifold 𝓘(ℂ,F) ∞ X]

include hzero e hinj hreg in
theorem normalLine_eq_pullback_of_section :
    (normalLine hi).picardClass = (L.pullback hi).picardClass :=
  ((normalProjectionOfSection s hi hzero e hinj hreg).picardClass_eq e hi hinj).symm

/-- Adjunction in terms of the line of the defining section. -/
def adjunctionOfSection :
    (((canonicalLine E M).tensor L).pullback hi).Iso (canonicalLine F X) := by
  rw [pullback_tensor]
  exact (normalProjectionOfSection s hi hzero e hinj hreg).adjunction e hi hinj

end ComplexGeometry.LineCocycle
