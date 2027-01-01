module

public import ComplexGeometry.Fibration.Connected.CurveFiberConstant
public import ComplexGeometry.Curve.Chart.CurveHolomorphic
public import ComplexGeometry.Fibration.Curve.CurveOpenMap
public import ComplexGeometry.Manifold.Function.Basic
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection

/-!
# Descent of holomorphic functions to a smooth curve

Work over any open of the curve. Only the regular fibers are assumed
preconnected. The comparison is the original ring homomorphism given
by composition with the projection.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}

variable (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)

variable (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))

include hp ho hs hpr hconn

/-- The descended function has uniquely determined values on the open. -/
theorem exists_holomorphicOn_curve {U : Set B} (hU : IsOpen U) {f : M → ℂ}
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f (p ⁻¹' U)) :
    ∃ g : B → ℂ, ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ∞ g U ∧ EqOn (g ∘ p) f (p ⁻¹' U) := by
  classical
  let g : B → ℂ := fun b ↦ f (Classical.choose (hs b))
  have hg : EqOn (g ∘ p) f (p ⁻¹' U) := by
    intro x hx
    exact (eq_of_same_fiber_curve hp ho hpr hconn hU hf hx
      (Classical.choose_spec (hs (p x))).symm).symm
  refine ⟨g, (contMDiffOn_comp_curve_iff_of_isClosedMap hp hs hpr.isClosedMap hU).mp ?_, hg⟩
  exact hf.congr hg

/-- For a proper open holomorphic surjection to a curve with preconnected regular fibers, pullback
of holomorphic functions over an open is bijective, including across critical values. -/
theorem bijective_holomorphicPullback_tube (U : Opens B) :
    Bijective (holomorphicPullback (contMDiff_tubeProjection hp U)) := by
  classical
  constructor
  · intro a b hab
    ext y
    obtain ⟨x, hx⟩ := hs y.val
    let z : fiberTube hp.continuous U := ⟨x, by change p x ∈ U; rw [hx]; exact y.property⟩
    have hz : tubeProjection hp.continuous U z = y := Subtype.ext hx
    have hh := congrArg (fun t : HolomorphicFunction E (fiberTube hp.continuous U) ↦ t z) hab
    simpa only [holomorphicPullback_apply, hz] using hh
  · intro s
    let f : M → ℂ := Function.extend (Subtype.val : fiberTube hp.continuous U → M) s (fun _ ↦ 0)
    have hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ f (p ⁻¹' U) := by
      intro x hx
      let z : fiberTube hp.continuous U := ⟨x, hx⟩
      have he : f ∘ (Subtype.val : fiberTube hp.continuous U → M) = s := by
        funext z
        exact Subtype.val_injective.extend_apply s (fun _ ↦ 0) z
      have hz : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (f ∘ (Subtype.val : fiberTube hp.continuous U → M)) z := by
        rw [he]
        exact s.contMDiff z
      exact (contMDiffAt_subtype_iff.mp hz).contMDiffWithinAt
    obtain ⟨g, hg, he⟩ := exists_holomorphicOn_curve hp ho hs hpr hconn U.isOpen hf
    have hgs : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (g ∘ (Subtype.val : U → B)) := by
      intro y
      exact contMDiffAt_subtype_iff.mpr ((hg y.val y.property).contMDiffAt (U.isOpen.mem_nhds y.property))
    refine ⟨⟨g ∘ Subtype.val, hgs⟩, ?_⟩
    ext z
    change g (p z.val) = s z
    exact (he z.property).trans (Subtype.val_injective.extend_apply s (fun _ ↦ 0) z)

/-- For a proper open holomorphic surjection to a curve with preconnected regular fibers, pullback
of global holomorphic functions is bijective. -/
theorem bijective_holomorphicPullback_curve :
    Bijective (holomorphicPullback hp) := by
  classical
  constructor
  · intro a b hab
    ext y
    obtain ⟨x, rfl⟩ := hs y
    exact congrArg (fun t : HolomorphicFunction E M ↦ t x) hab
  · intro f
    obtain ⟨g, hg, he⟩ := exists_holomorphicOn_curve hp ho hs hpr hconn isOpen_univ
      (U := Set.univ) f.contMDiff.contMDiffOn
    refine ⟨⟨g, contMDiffOn_univ.mp hg⟩, ?_⟩
    ext x
    exact he (mem_univ x)

end ComplexGeometry
