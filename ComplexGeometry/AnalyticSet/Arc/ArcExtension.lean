module

public import ComplexGeometry.Manifold.Function.Basic
import ComplexGeometry.Curve.Removable.Countable
import ComplexGeometry.Manifold.Chart.ChartFunctions

/-!
# Removable singularities detected along a single arc

A function is given on a punctured open in a complex curve. A
continuous limit along a map covering all punctured neighbourhoods
suffices to extend the function holomorphically.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {b : B} {φ : ℂ → B}
  {U W : Opens B}

theorem exists_extension_of_punctured_arc (hb : b ∈ U) (i : W ≤ U)
    (hW : ∀ x ∈ U, x ≠ b → x ∈ W) (hWb : b ∉ W)
    (f : HolomorphicFunction ℂ W) (hφ : Filter.map φ (𝓝[≠] 0) = 𝓝[≠] b)
    {g : ℂ → ℂ} (hg : ContinuousAt g 0)
    (he : ∀ᶠ z in 𝓝[≠] 0, ∀ y : W, φ z = y.val → f y = g z) :
    ∃ k : HolomorphicFunction ℂ U, holomorphicRestrict i k = f := by
  classical
  let F : B → ℂ := fun x ↦ if hx : x ∈ W then f ⟨x, hx⟩ else g 0
  have hF (x : B) (hx : x ∈ W) : F x = f ⟨x, hx⟩ := by simp [F, hx]
  have hFb : F b = g 0 := by simp [F, hWb]
  have hφt : Tendsto φ (𝓝[≠] 0) (𝓝[≠] b) := by
    rw [Tendsto, hφ]
  have hφW : ∀ᶠ z in 𝓝[≠] 0, φ z ∈ W := by
    apply hφt.eventually
    filter_upwards [mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hb),
      self_mem_nhdsWithin] with y hy hyn
    apply hW y hy
    simpa using hyn
  have hcomp : (F ∘ φ) =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [hφW, he] with z hz hze
    exact (hF (φ z) hz).trans (hze ⟨φ z, hz⟩ rfl)
  have hg' : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) := hg.mono_left inf_le_left
  have ht : Tendsto F (𝓝[≠] b) (𝓝 (g 0)) := by
    rw [← hφ, tendsto_map'_iff]
    exact hg'.congr' hcomp.symm
  obtain ⟨R, hR, hRa⟩ := exists_local_representative f
  have hreg : ∀ x ∈ W, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ F x := by
    intro x hx
    apply (hRa x hx).congr_of_eventuallyEq
    filter_upwards [W.isOpen.mem_nhds hx] with y hy
    exact (hF y hy).trans (hR ⟨y, hy⟩).symm
  have hcontb : ContinuousAt F b := by
    apply continuousAt_iff_punctured_nhds.mpr
    simpa only [hFb] using ht
  have hcont : ContinuousOn F U := by
    intro x hx
    by_cases hxb : x = b
    · subst x
      exact hcontb.continuousWithinAt
    · exact (hreg x (hW x hx hxb)).continuousAt.continuousWithinAt
  have hmd : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ F U := by
    apply contMDiffOn_curve_of_countable_exception U.isOpen hcont (Set.countable_singleton b)
    intro x hx hxb
    exact (hreg x (hW x hx (by simpa using hxb))).mdifferentiableAt (by simp)
  let k : HolomorphicFunction ℂ U := ⟨F ∘ Subtype.val, hmd.comp_contMDiff contMDiff_subtypeVal (by intro x; exact x.property)⟩
  refine ⟨k, ?_⟩
  ext x
  exact hF x.val x.property

end ComplexGeometry
