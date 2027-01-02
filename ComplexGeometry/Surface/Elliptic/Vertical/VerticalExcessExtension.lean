module

import ComplexGeometry.Surface.Elliptic.Vertical.FiberExcessExtension
import ComplexGeometry.Surface.Elliptic.Vertical.ExcessUnit
public import ComplexGeometry.Surface.Elliptic.Flow.VerticalField
public import ComplexGeometry.Surface.Elliptic.Vertical.VerticalExcess

/-!
# Cancellation by the product over the exceptional values
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (hU : IsPrimitiveCorrection hp hs U) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (S : Set B) [Fintype S]
  (hr : ∀ b, b ∉ S → ∀ y, p y = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p y))

include hr in
theorem exists_verticalExcess_extension {x : X} {i : κ} (hi : p x ∈ R.domain i) :
    let A := verticalExcessLine hp hs S
    ∃ W : X → E, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ W x ∧
      ((p x ∈ S → x ∈ hypersurfaceRegularLocus E (p ⁻¹' {p x})) → W x ≠ 0) ∧
      ∀ᶠ y in 𝓝 x, U.val y ≠ 0 →
        A.coeff (verticalExcessSection hp hs S).val (A.indexAt x) y • W y =
          chartVelocity (verticalField hp hs R U hU e i) x y := by
  let A := verticalExcessLine hp hs S
  let v := verticalExcessSection hp hs S
  by_cases hx : p x ∈ S
  · obtain ⟨u,hu,hu₀,he⟩ := exists_unit_verticalExcess hp hs S hx
    obtain ⟨W,hw,hw₀,hwv⟩ := exists_fiberExcess_extension hp hs R U hU e hi
    refine ⟨fun y ↦ (u y)⁻¹ • W y, (hu.inv₀ hu₀).smul hw,
      fun hh ↦ smul_ne_zero (inv_ne_zero hu₀) (hw₀ (hh hx)), ?_⟩
    filter_upwards [hwv,hu.continuousAt.eventually_ne hu₀] with y hy hne
    intro h
    rw [he,smul_smul,mul_comm (u y),mul_assoc,mul_inv_cancel₀ hne,mul_one]
    exact hy h
  · let F := verticalField hp hs R U hU e i
    let g := A.coeff v.val (A.indexAt x)
    have hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x := A.mem_sections_iff_at_index.mp v.property x
    have hn : g x ≠ 0 := by
      rw [show g x = v.val x from A.coeff_indexAt _ x]
      exact verticalExcessSection_ne_zero hp hs S hx
    refine ⟨fun y ↦ (g y)⁻¹ • chartVelocity F x y,
      (hg.inv₀ hn).smul (holomorphic_verticalField hp hs R U hU e hi),?_,?_⟩
    · intro _
      simp only [chartVelocity_self]
      exact smul_ne_zero (inv_ne_zero hn)
        (verticalField_ne_zero_of_regular hp hs R U hU e hi (hr _ hx))
    · filter_upwards [hg.continuousAt.eventually_ne hn] with y hy
      intro _
      exact smul_inv_smul₀ hy _

end ComplexGeometry
