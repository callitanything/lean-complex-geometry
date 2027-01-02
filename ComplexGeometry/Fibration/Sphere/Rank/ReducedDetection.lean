module

import ComplexGeometry.Sheaf.InverseImage.Restriction.RestrictionSmooth
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Sheaf.InverseImage.Germ.SubsetRestriction
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
import ComplexGeometry.Sheaf.Fiber.Rank.FiberDetection
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Detection of first holomorphic cohomology on a reduced regular fiber
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hp hsurj hc

theorem exists_regular_holomorphicRestriction_ne_zero {x : holomorphicCohomology E X 1}
    (hx : x ≠ 0) :
    ∃ b : RiemannSphere, (∀ y, p y = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p y)) ∧
      holomorphicRestriction E (p ⁻¹' {b}) 1 x ≠ 0 := by
  classical
  by_contra hn
  have hvan : ∀ b : RiemannSphere,
      (∀ y, p y = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p y)) →
      holomorphicRestriction E (p ⁻¹' {b}) 1 x = 0 := by
    intro b hb
    by_contra hz
    exact hn ⟨b, hb, hz⟩
  let K : Set RiemannSphere := p '' {y | ¬ Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p y)}
  have hK : K.Finite := finite_criticalValues_curve hp hp.continuous.isClosedMap
  obtain ⟨b, hb⟩ := hK.exists_notMem
  obtain ⟨y, hy⟩ := hsurj b
  have hsur : Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p y) := by
    by_contra hn'
    exact hb ⟨y, hn', hy⟩
  let f : E →ₗ[ℂ] ℂ := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p y).toLinearMap
  let F := LinearMap.ker f
  have hf : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsur
  have hdim : Module.finrank ℂ E = Module.finrank ℂ (F × ℂ) := by
    have hr := LinearMap.finrank_range_add_finrank_ker f
    rw [hf, finrank_top, Module.finrank_self] at hr
    rw [Module.finrank_prod, Module.finrank_self]
    exact hr.symm.trans (Nat.add_comm _ _)
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hdim
  have hd : ∀ b ∉ K, ∀ y, p y = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p y) := by
    intro b hb y hy
    by_contra hn'
    exact hb ⟨y, hn', hy⟩
  have hconn : ∀ b ∉ K, IsConnected (p ⁻¹' {b}) := by
    intro b hb
    obtain ⟨y, hy⟩ := hsurj b
    exact ⟨⟨y, hy⟩, hc b (hd b hb)⟩
  apply hx
  apply eq_zero_of_holomorphicCohomologyPullback_fibers e hp hK hd hconn x
  intro c hck
  let A := regularFiberAtlas e hp c (hd c hck)
  let : ChartedSpace F ↥(p ⁻¹' {c}) := A.chartedSpace
  change holomorphicCohomologyPullback A.contMDiff_val 1 x = 0
  rw [holomorphicCohomologyPullback_restriction A.contMDiff_val, hvan c (hd c hck), map_zero]
  rfl

end ComplexGeometry
