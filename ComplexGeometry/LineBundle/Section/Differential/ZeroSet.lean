module

public import ComplexGeometry.LineBundle.Basic
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Algebra.AlternatingForm.CovectorChange
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The differential of a line bundle section along its zero set

A change of frame contributes a term proportional to the value of the
section. At a zero the remaining covector transforms as a line-valued form.
-/

@[expose] public noncomputable section

open Function Module Filter
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι} (s : L.sections)

/-- Differentiate the coefficient in the frame at the given point.
This is intrinsic at zeros of the section. -/
def sectionDifferential (x : M) : E →ₗ[ℂ] ℂ :=
  modelDifferential E ℂ (L.coeff s.val (L.indexAt x)) x

variable {x : M} {j : ι}

theorem sectionDifferential_change (hx : s.val x = 0) (hj : x ∈ L.domain j) :
    modelDifferential E ℂ (L.coeff s.val j) x =
      L.factor (L.indexAt x) j x • sectionDifferential s x := by
  let i := L.indexAt x
  have ho := ((L.domain i).isOpen.inter (L.domain j).isOpen).mem_nhds
    (show x ∈ _ from ⟨L.mem_domain x,hj⟩)
  have he : L.coeff s.val j =ᶠ[𝓝 x] L.factor i j * L.coeff s.val i := by
    filter_upwards [ho] with y hy
    exact L.coeff_change s.val hy.1 hy.2
  have ha := ((L.regular i j x ⟨L.mem_domain x,hj⟩).contMDiffAt ho).mdifferentiableAt (by simp)
  have hb := ((L.mem_sections_iff_at_index.mp s.property) x).mdifferentiableAt (by simp)
  have h := ((ha.hasMFDerivAt.mul hb.hasMFDerivAt).congr_of_eventuallyEq_abuse he).mfderiv
  apply LinearMap.ext
  intro v
  have hv : modelDifferential E ℂ (L.coeff s.val j) x v =
      L.factor i j x * sectionDifferential s x v +
        L.coeff s.val (L.indexAt x) x * modelDifferential E ℂ (L.factor i j) x v :=
    congrArg (fun g : TangentSpace 𝓘(ℂ,E) x →L[ℂ] ℂ ↦ g v) h
  rw [L.coeff_indexAt,hx,zero_mul,add_zero] at hv
  exact hv

theorem surjective_sectionDifferential_iff (hx : s.val x = 0) (hj : x ∈ L.domain j) :
    Surjective (sectionDifferential s x) ↔
      Surjective (modelDifferential E ℂ (L.coeff s.val j) x) := by
  rw [sectionDifferential_change s hx hj]
  have hn := L.factor_ne_zero (L.mem_domain x) hj
  refine ⟨fun h ↦ surjective_smul_covector h hn,fun h ↦ ?_⟩
  simpa only [inv_smul_smul₀ hn] using surjective_smul_covector h (inv_ne_zero hn)

/-- Transversality to the zero section of a holomorphic line. -/
def IsTransverseSection : Prop := ∀ x, s.val x = 0 → Surjective (sectionDifferential s x)

end ComplexGeometry.LineCocycle
