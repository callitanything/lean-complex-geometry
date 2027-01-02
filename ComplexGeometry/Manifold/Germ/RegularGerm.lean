module

import ComplexGeometry.Fibration.RegularFiber.RegularVanishing
import ComplexGeometry.Manifold.Open.OpenInclusion
import ComplexGeometry.Manifold.Germ.AnalyticChart
public import ComplexGeometry.Curve.Chart.SingleParameter

/-!
# Division by a regular holomorphic germ

Restrict a local defining function to a domain where it is a holomorphic
map. This allows the division theorem for maps to curves to be used
without choosing a global representative of a divisor.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  {f g : M → ℂ} {x : M}

theorem exists_regular_restriction (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hd : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f x)) :
    ∃ (U : Opens M) (hx : x ∈ U), ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (f ∘ (Subtype.val : U → M)) ∧
      Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (f ∘ (Subtype.val : U → M)) ⟨x,hx⟩) := by
  obtain ⟨V,hV,hVo,hx⟩ := mem_nhds_iff.mp (eventually_contMDiffAt_scalar hf)
  let U : Opens M := ⟨V,hVo⟩
  let a : U := ⟨x,hx⟩
  refine ⟨U,hx,fun z ↦ contMDiffAt_subtype_iff.mpr (hV z.property),?_⟩
  have hv := isLocalDiffeomorph_openVal 𝓘(ℂ,E) U a
  let hi := hv.mfderivToContinuousLinearEquiv (by simp)
  rw [mfderiv_comp a (hf.mdifferentiableAt (by simp))
    (hv.contMDiffAt.mdifferentiableAt (by simp))]
  exact hd.comp hi.surjective

theorem isSingleParameter_id :
    IsSingleParameter (⟨id,contMDiff_id⟩ : HolomorphicFunction ℂ ℂ) 0 := by
  refine ⟨fun _ h ↦ h,?_⟩
  have he : (id : ℂ → ℂ) = curveParameter 0 := by
    funext z
    change z = z - 0
    rw [sub_zero]
  change curveOrderAt id 0 = 1
  rw [he,curveOrderAt_curveParameter]

variable (e : E ≃ₗ[ℂ] F × ℂ)

include e in
theorem exists_factor_of_regular_germ (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hx : f x = 0) (hd : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f x))
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)
    (hz : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0) :
    ∃ u : M → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ u x ∧
      ∀ᶠ y in 𝓝 x, g y = u y * f y := by
  obtain ⟨U,hxU,hp,hs⟩ := exists_regular_restriction hf hd
  let a : U := ⟨x,hxU⟩
  have he : map (Subtype.val : U → M) (𝓝 a) = 𝓝 x := U.isOpenEmbedding'.map_nhds_eq a
  have hg' : ∀ᶠ z in 𝓝 a, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (g ∘ (Subtype.val : U → M)) z := by
    have ht := eventually_contMDiffAt_scalar hg
    rw [← he,eventually_map] at ht
    exact ht.mono fun z h ↦ contMDiffAt_subtype_iff.mpr h
  rw [← he,eventually_map] at hz
  obtain ⟨v,hv,hve⟩ := exists_factor_of_regular_vanishing e hp isSingleParameter_id
    (x := a) hx hs hg' hz
  let u := Function.extend (Subtype.val : U → M) v (fun _ ↦ 0)
  have hu (z : U) : u z = v z := Subtype.val_injective.extend_apply _ _ z
  refine ⟨u,?_,?_⟩
  · apply (contMDiffAt_subtype_iff (f := u) (x := a)).mp
    exact hv.self_of_nhds.congr_of_eventuallyEq (Eventually.of_forall hu)
  · rw [← he,eventually_map]
    filter_upwards [hve] with z hz
    rw [hu]
    exact hz

end ComplexGeometry
