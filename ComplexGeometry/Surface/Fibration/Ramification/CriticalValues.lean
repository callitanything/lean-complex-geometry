module

import ComplexGeometry.Surface.Fibration.Ramification.Cancellation
import ComplexGeometry.Surface.Fibration.Ramification.Chart
public import ComplexGeometry.Surface.Fibration.Ramification.Divisor
public import ComplexGeometry.Algebra.AlternatingForm.SurfaceVector
import ComplexGeometry.Surface.Fibration.VerticalField.SurfaceChartVector
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# Cancellation over the critical values of a map to a curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p) (S : Set B) [Fintype S]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (hS : S = p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)})

include hS in
theorem exists_verticalRamification_cancellation (x : X) :
    let R := verticalRamificationLine hp hs S
    ∃ W : X → E, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ W x ∧
      ((p x ∈ S → x ∈ hypersurfaceRegularLocus E (p ⁻¹' {p x})) → W x ≠ 0) ∧
      ∀ᶠ y in 𝓝 x, R.coeff (verticalRamificationSection hp hs S).val (R.indexAt x) y • W y =
        surfaceVector e (chartDifferential E ℂ (curveParameter (p x) ∘ p) x y) := by
  by_cases hx : p x ∈ S
  · obtain ⟨u,hu,h₀,he⟩ := exists_unit_verticalRamification hp hs S hx
    obtain ⟨W,hW,hn,hw⟩ := exists_fiberRamification_cancellation hp hs e x
    refine ⟨fun y ↦ (u y)⁻¹ • W y, (hu.inv₀ h₀).smul hW,
      fun h ↦ smul_ne_zero (inv_ne_zero h₀) (hn (h hx)),?_⟩
    filter_upwards [hw,hu.continuousAt.eventually_ne h₀] with y hy hne
    rw [he,smul_smul,mul_comm (u y),mul_assoc,mul_inv_cancel₀ hne,mul_one,hy]
  · let R := verticalRamificationLine hp hs S
    let c := R.coeff (verticalRamificationSection hp hs S).val (R.indexAt x)
    have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ c x :=
      R.mem_sections_iff_at_index.mp (verticalRamificationSection hp hs S).property x
    have hn : c x ≠ 0 := by
      dsimp only [c]
      rw [coeff_indexAt]
      exact verticalRamificationSection_ne_zero hp hs S hx
    have hd : Surjective (modelDifferential E ℂ p x) := by
      rw [hS] at hx
      exact Classical.byContradiction fun h ↦ hx ⟨x,h,rfl⟩
    have ht := (contMDiffAt_curveParameter (p x)).comp x (hp x)
    refine ⟨fun y ↦ (c y)⁻¹ • surfaceVector e (chartDifferential E ℂ (curveParameter (p x) ∘ p) x y),
      (hc.inv₀ hn).smul (contMDiffAt_chartVector e ht),?_,?_⟩
    · intro _
      dsimp only
      rw [relativeDifferential_self hp]
      rw [LinearMap.surjective_iff_ne_zero] at hd
      simp [hn,hd]
    filter_upwards [hc.continuousAt.eventually_ne hn] with y hy
    exact smul_inv_smul₀ hy _

end ComplexGeometry
