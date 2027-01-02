module

import ComplexGeometry.Topology.Homotopy.PatchRetraction
public import ComplexGeometry.Topology.Cohomology.Linear.RetractClass
import ComplexGeometry.Curve.Germ.CurveRetraction
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import ComplexGeometry.Curve.Germ.CommonCurveCoordinate
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A neighborhood retraction with a holomorphic germ at a chosen point
-/

public section

open Function Filter Set
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

open Singular.Supported

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [T2Space B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {U : Set X} (f : C(B, X))

omit [T2Space B] in
theorem exists_retraction_holomorphic_near
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ f) (he : Topology.IsEmbedding f)
    (hU : IsOpen U) (hs : range f ⊆ U) (r : C(U, B)) (hr : LeftInverse r (intoSubset f hs))
    (b : B) (hd : Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) f b)) :
    ∃ r' : C(U, B), LeftInverse r' (intoSubset f hs) ∧
    ∃ g : X → B, g (f b) = b ∧ ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g (f b) ∧
      (∀ᶠ t in 𝓝 b, g (f t) = t) ∧ r' =ᶠ[𝓝 (intoSubset f hs b)] g ∘ Subtype.val := by
  obtain ⟨p,hp,hpf,-⟩ := exists_common_curve_coordinate (hf b) (hf b) hd hd rfl
  obtain ⟨g,hgb,hg,-,hfg⟩ := exists_local_curve_retraction he
    (show f b = f b from rfl) hp hpf hpf
  have hl : ∀ᶠ t in 𝓝 b, g (f t) = t := by
    filter_upwards [(f.continuous.tendsto b).eventually hfg] with t ht
    exact he.injective (ht (mem_range_self t))
  have hc : ∀ᶠ y in 𝓝 (f b), ContinuousAt g y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hg.of_le (by simp))).mono fun _ h ↦ h.continuousAt
  let := ChartedSpace.locallyCompactSpace E X
  let := hU.locallyCompactSpace
  have hv : Tendsto (Subtype.val : U → X) (𝓝 (intoSubset f hs b)) (𝓝 (f b)) :=
    continuous_subtypeVal.tendsto _
  obtain ⟨r',hr',heq⟩ := exists_continuous_eqOn_of_germ ℂ r (g := g ∘ Subtype.val)
    (mem_range_self (f := intoSubset f hs) b)
    ((hv.eventually hc).mono fun _ h ↦ h.comp continuous_subtypeVal.continuousAt) (by
      filter_upwards [hv.eventually hfg] with y hy
      rintro ⟨t,rfl⟩
      exact (he.injective (hy (mem_range_self t))).trans (hr t).symm)
  exact ⟨r', fun t ↦ (hr' (mem_range_self t)).trans (hr t),g,hgb,hg,hl,heq⟩

end ComplexGeometry
