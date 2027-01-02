module

import ComplexGeometry.Sheaf.Fiber.Rank.FiberDetection
import ComplexGeometry.Fibration.Sphere.Edge.FirstEdge
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue

/-!
# First higher direct image sections are detected outside a finite subset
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
  {S : Set RiemannSphere} (hs : S.Finite)
  (hd : ∀ x, p x ∉ S → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hs hsurj hc

set_option backward.isDefEq.respectTransparency false in
/-- Equality of values on a cofinite set of regular fibers suffices.
No assumption on the local freeness of the direct image is required. -/
theorem holomorphicFirstValue_ext_sphere
    {s t : moduleCohomology (holomorphicFirstDirectImage hp) 0}
    (h : ∀ b, ∀ hb : b ∉ S,
      let A := regularFiberAtlas e hp b (fun x hx ↦ hd x (hx.symm ▸ hb))
      letI := A.chartedSpace
      holomorphicFirstValue hp A.contMDiff_val (b := b) (fun z ↦ z.property) s =
        holomorphicFirstValue hp A.contMDiff_val (b := b) (fun z ↦ z.property) t) :
    s = t := by
  have hproper : IsProperMap p := hp.continuous.isProperMap
  have hd' : ∀ b ∉ S, ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) :=
    fun b hb x hx ↦ hd x (hx.symm ▸ hb)
  have hconn : ∀ b ∉ S, IsConnected (p ⁻¹' {b}) := by
    intro b hb
    obtain ⟨x, hx⟩ := hsurj b
    exact ⟨⟨x, hx⟩, hc b (hd' b hb)⟩
  obtain ⟨u, hu⟩ := (bijective_holomorphicFirstEdge_sphere hp hproper hsurj hc).2 s
  obtain ⟨v, hv⟩ := (bijective_holomorphicFirstEdge_sphere hp hproper hsurj hc).2 t
  have hzero : u - v = 0 := by
    apply eq_zero_of_holomorphicCohomologyPullback_fibers e hp hs hd' hconn
    intro b hb
    let A := regularFiberAtlas e hp b (hd' b hb)
    let := A.chartedSpace
    have hh := h b hb
    dsimp only at hh ⊢
    rw [← hu, ← hv, holomorphicFirstValue_edge, holomorphicFirstValue_edge] at hh
    rw [map_sub, hh, sub_self]
  have huv : u = v := sub_eq_zero.mp hzero
  exact hu.symm.trans ((congrArg (holomorphicFirstEdge hp) huv).trans hv)

end ComplexGeometry
