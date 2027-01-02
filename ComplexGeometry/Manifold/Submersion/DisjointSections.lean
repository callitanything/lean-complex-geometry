module

import ComplexGeometry.Manifold.Submersion.SubmersionSection
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Simultaneous holomorphic sections through finitely many distinct points
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
variable {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)

include hp in
/-- Only the prescribed points of the central fiber need be regular. -/
theorem exists_disjoint_sections_of_regular_points [T2Space M]
    (e : E ≃ₗ[ℂ] ℂ × ℂ) {ι : Type*} [Finite ι] {b : B} {x : ι → M}
    (hx : Injective x) (hb : ∀ i, p (x i) = b)
    (hd : ∀ i, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p (x i))) :
    ∃ (U : Opens B) (h : b ∈ U), IsConnected (U : Set B) ∧
      ∃ g : ι → U → fiberTube hp.continuous U,
        (∀ i, ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ (g i)) ∧
        (∀ i, LeftInverse (tubeProjection hp.continuous U) (g i)) ∧
        (∀ i, (g i ⟨b,h⟩).val = x i) ∧ ∀ z, Injective (fun i ↦ g i z) := by
  classical
  choose V s hv hs hs' hr using
    fun i ↦ exists_local_section_of_surjective_mfderiv e hp (hd i)
  have hv' (i) : b ∈ V i := hb i ▸ hv i
  have he (i) : s i b = x i := by rw [← hb i]; exact hs i
  have hc (i) : ContinuousAt (s i) b :=
    ((hs' i b (hv' i)).contMDiffAt ((V i).isOpen.mem_nhds (hv' i))).continuousAt
  have ha : ∀ᶠ z in 𝓝 b, Injective fun i ↦ s i z := by
    have hh : ∀ᶠ z in 𝓝 b, ∀ i j, s i z = s j z → i = j := by
      refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ _ ↦ hij
      have hne : s i b ≠ s j b := by rw [he,he]; exact hx.ne hij
      have ho := isOpen_ne_fun (continuous_fst (X := M) (Y := M)) continuous_snd
      filter_upwards [((hc i).prodMk_nhds (hc j)).eventually (ho.eventually_mem hne)]
        with z hz
      exact fun eq ↦ (hz eq).elim
    exact hh.mono fun z hz i j ↦ hz i j
  have hw : ∀ᶠ z in 𝓝 b, ∀ i, z ∈ V i :=
    eventually_all.mpr fun i ↦ (V i).isOpen.eventually_mem (hv' i)
  let := ChartedSpace.locallyConnectedSpace ℂ B
  obtain ⟨W,hW,ho,hb',hc'⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
    inferInstance b _ (hw.and ha)
  let U : Opens B := ⟨W,ho⟩
  have hh (i) (z : U) : p (s i z) = z := hr i z ((hW z.property).1 i)
  let g (i) (z : U) : fiberTube hp.continuous U :=
    ⟨s i z,show p (s i z) ∈ U from (hh i z).symm ▸ z.property⟩
  refine ⟨U,hb',hc',g,?_,fun i z ↦ Subtype.ext (hh i z),he,?_⟩
  · intro i
    apply (ContMDiff.subtypeVal_comp_iff (fiberTube hp.continuous U) _).mp
    exact (hs' i).comp_contMDiff contMDiff_subtypeVal (fun z ↦ (hW z.property).1 i)
  · intro z i j h
    exact (hW z.property).2 (congrArg Subtype.val h)

end ComplexGeometry
