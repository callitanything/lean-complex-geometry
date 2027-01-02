module

import Mathlib.Topology.Separation.CompletelyRegular

import ComplexGeometry.Fibration.Stein.RankOne.ScalarFactor
import ComplexGeometry.Fibration.RegularValue.CurveCriticalValues
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Topology.Map.Compact.CountableImage
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Images of scalar fibers in rank one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {f g : X → ℂ}
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f) (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ g)
  (hfg : ∀ (y : X) (v w : E),
    modelDifferential E ℂ f y v * modelDifferential E ℂ g y w =
    modelDifferential E ℂ f y w * modelDifferential E ℂ g y v)
  (ho : IsOpenMap f)

include e hf hg hfg ho

theorem eventually_eq_of_cross_at_regular {x : X}
    (hx : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) g x)) :
    ∀ᶠ y in 𝓝 x, f y = f x → g y = g x := by
  obtain ⟨a,ha,he⟩ := exists_scalar_factor_of_cross e hf hg hfg hx
  have hn : ∀ᶠ z in 𝓝[≠] g x, a z ≠ f x := by
    apply (ha.eventually_eq_or_eventually_ne (analyticAt_const (v := f x))).resolve_left
    intro h
    have ht : ∀ᶠ y in 𝓝 x, f y = f x := he.trans ((hg x).continuousAt.eventually h)
    obtain ⟨V,hV,hVo,hxV⟩ := mem_nhds_iff.mp ht
    have hi : f '' V = {f x} := Set.ext fun z ↦
      ⟨by rintro ⟨y,hy,rfl⟩; exact hV hy,by rintro rfl; exact mem_image_of_mem f hxV⟩
    have hO := ho V hVo
    rw [hi,isOpen_singleton_iff_punctured_nhds] at hO
    exact (NeBot.ne inferInstance) hO
  rw [eventually_nhdsWithin_iff] at hn
  filter_upwards [he,(hg x).continuousAt.eventually hn] with y hy hne heq
  exact by_contra fun h ↦ hne h (hy.symm.trans heq)

variable [SecondCountableTopology X]

theorem countable_image_fiber_of_cross (c : ℂ) : (g '' (f ⁻¹' {c})).Countable := by
  let T := {x | Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) g x)}
  have ht : (g '' (f ⁻¹' {c} ∩ T)).Countable := by
    apply countable_image_of_locally
    rintro x ⟨hx,hx'⟩
    refine ⟨_,eventually_eq_of_cross_at_regular e hf hg hfg ho hx',?_⟩
    apply (countable_singleton (g x)).mono
    rintro _ ⟨y,⟨⟨hy,_⟩,he⟩,rfl⟩
    exact he ((show f y = c from hy).trans (show f x = c from hx).symm)
  apply (ht.union (countable_criticalValues_curve hg)).mono
  rintro _ ⟨x,hx,rfl⟩
  by_cases h : x ∈ T
  · exact .inl (mem_image_of_mem g ⟨hx,h⟩)
  · exact .inr (mem_image_of_mem g h)

theorem eqOn_fiber_of_cross {S : Set X} (hc : IsPreconnected S) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) (h : ∀ z ∈ S, f z = f x) : g y = g x := by
  have hs := (countable_image_fiber_of_cross e hf hg hfg ho (f x)).isTotallyDisconnected
    (g '' S) (image_mono (show S ⊆ f ⁻¹' {f x} from h)) (hc.image g hg.continuous.continuousOn)
  exact hs (mem_image_of_mem g hy) (mem_image_of_mem g hx)

end ComplexGeometry
