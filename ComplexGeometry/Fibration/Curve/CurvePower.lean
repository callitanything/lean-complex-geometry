module

public import ComplexGeometry.Curve.Germ.CurveOrder
public import ComplexGeometry.Fibration.Curve.CurveDescent

/-!
# Testing powers of functions pulled back from a curve

A holomorphic power identity up to a holomorphic unit forces
divisibility of the order downstairs, also over a singular fiber.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)

variable [SecondCountableTopology M] (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))

include e hp ho hs hpr hconn

theorem dvd_curveOrderAt_of_power_pullback {U : Set B} (hU : IsOpen U) {b : B} (hb : b ∈ U)
    {f : B → ℂ} (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b)
    {g c : M → ℂ} {n : ℕ}
    (hg : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ g (p ⁻¹' U))
    (hc : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ c (p ⁻¹' U))
    (hn : ∀ x, p x = b → c x ≠ 0)
    (he : ∀ x, p x ∈ U → g x ^ n = c x * f (p x)) :
    (n : ℕ∞) ∣ curveOrderAt f b := by
  obtain ⟨g', hg', hge⟩ := exists_holomorphicOn_curve e hp ho hs hpr hconn hU hg
  obtain ⟨c', hc', hce⟩ := exists_holomorphicOn_curve e hp ho hs hpr hconn hU hc
  have hga := (hg' b hb).contMDiffAt (hU.mem_nhds hb)
  have hca := (hc' b hb).contMDiffAt (hU.mem_nhds hb)
  have hc0 : c' b ≠ 0 := by
    obtain ⟨x, hx⟩ := hs b
    have hxU : p x ∈ U := hx ▸ hb
    have hh := hce hxU
    change c' (p x) = c x at hh
    rw [hx] at hh
    exact hh.symm ▸ hn x hx
  have heq : (fun z ↦ g' z ^ n) =ᶠ[𝓝 b] (fun z ↦ c' z * f z) := by
    filter_upwards [hU.mem_nhds hb] with z hz
    obtain ⟨x, hx⟩ := hs z
    have hxU : p x ∈ U := hx ▸ hz
    have h₁ := hge hxU
    have h₂ := hce hxU
    change g' (p x) = g x at h₁
    change c' (p x) = c x at h₂
    rw [hx] at h₁ h₂
    rw [h₁, h₂, ← hx]
    exact he x hxU
  have ho' := curveOrderAt_congr heq
  rw [curveOrderAt_pow hga, curveOrderAt_mul hca hf, (curveOrderAt_eq_zero hca).mpr hc0,
    zero_add] at ho'
  exact ⟨curveOrderAt g' b, ho'.symm⟩

omit e hp ho hs hpr hconn [SecondCountableTopology M] [IsManifold 𝓘(ℂ) ∞ B] in
/-- A simple zero excludes all nontrivial powers. -/
theorem eq_one_of_dvd_simple_order {n : ℕ} {f : B → ℂ} {b : B}
    (hd : (n : ℕ∞) ∣ curveOrderAt f b) (hf : curveOrderAt f b = 1) :
    n = 1 := by
  obtain ⟨k, hk⟩ := hd
  rw [hf] at hk
  have h := congrArg ENat.toNat hk
  simp only [ENat.toNat_one, ENat.toNat_mul, ENat.toNat_natCast] at h
  exact Nat.eq_one_of_mul_eq_one_right h.symm

end ComplexGeometry
