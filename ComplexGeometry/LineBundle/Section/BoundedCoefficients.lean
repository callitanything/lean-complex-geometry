module

import ComplexGeometry.Curve.Removable.BoundedCurveLimits
import ComplexGeometry.LineBundle.Frame.GlueCoefficients
public import ComplexGeometry.LineBundle.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Fibration.Connected.CodiscreteFibers
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Removal of isolated singularities of bounded line bundle coefficients
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {ι : Type*} (L : LineCocycle ℂ B ι)

/-- The bound is local in each frame and may depend on the center.
Only the identities on the specified set are imposed on the input. -/
theorem existsUnique_section_of_bounded_coefficients {S : Set B} (hS : S ∈ codiscrete B)
    (f : ι → B → ℂ)
    (hf : ∀ i, ∀ b ∈ L.domain i, b ∈ S → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (f i) b)
    (hb : ∀ i, ∀ b ∈ L.domain i, ∃ C : ℝ, ∀ᶠ c in 𝓝 b, c ∈ S → ‖f i c‖ ≤ C)
    (he : ∀ i j, ∀ b ∈ L.domain i, b ∈ L.domain j → b ∈ S →
      f j b = L.factor i j b * f i b) :
    ∃! s : L.sections, ∀ i, ∀ b ∈ L.domain i, b ∈ S → L.coeff s.val i b = f i b := by
  let g := fun i b ↦ limUnder (𝓝[≠] b) (f i)
  have hg (i : ι) (b : B) (hi : b ∈ L.domain i) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (g i) b := by
    obtain ⟨C,hC⟩ := hb i b hi
    apply contMDiffAt_punctured_limits (C := C)
    filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.mp hS b,
      nhdsWithin_le_nhds ((L.domain i).isOpen.mem_nhds hi),
      hC.filter_mono nhdsWithin_le_nhds] with c hc hci hcc
    exact ⟨(hf i c hci hc).mdifferentiableAt (by simp),hcc hc⟩
  have he' (i : ι) (b : B) (hi : b ∈ L.domain i) (hs : b ∈ S) : g i b = f i b :=
    punctured_limit_of_continuousAt (hf i b hi hs).continuousAt
  have hglue (j i : ι) (b : B) (hj : b ∈ L.domain j) (hi : b ∈ L.domain i) :
      g j b = L.factor i j b * g i b := by
    let := nhdsNE_neBot_curve b
    have ho := ((L.domain i).isOpen.inter (L.domain j).isOpen).mem_nhds
      (show b ∈ _ from ⟨hi,hj⟩)
    have hF := ((L.regular i j b ⟨hi,hj⟩).contMDiffAt ho).continuousAt
    apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] b)
      ((hg j b hj).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hF.mul (hg i b hi).continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.mp hS b,
      nhdsWithin_le_nhds ho] with c hc hc'
    exact (he' j c hc'.2 hc).trans
      ((he i j c hc'.1 hc'.2 hc).trans (congrArg (L.factor i j c * ·) (he' i c hc'.1 hc).symm))
  obtain ⟨s,hs,hu⟩ := L.existsUnique_section_of_coefficients (fun i ↦ L.domain i) id g
    (fun i ↦ (L.domain i).isOpen) (fun b ↦ ⟨_,L.mem_domain b⟩) (fun _ ↦ Subset.rfl) hg hglue
  refine ⟨s,fun i b hi h ↦ (hs i b hi).trans (he' i b hi h),?_⟩
  intro r hr
  apply hu
  intro i b hi
  let := nhdsNE_neBot_curve b
  have hd := (L.domain i).isOpen.mem_nhds hi
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] b)
    (((r.property i b hi).contMDiffAt hd).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg i b hi).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.mp hS b,
    nhdsWithin_le_nhds hd] with c hc hci
  exact (hr i c hci hc).trans (he' i c hci hc).symm

end ComplexGeometry.LineCocycle
