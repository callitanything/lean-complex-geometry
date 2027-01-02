module

import ComplexGeometry.Curve.Branch.BranchConductor
import ComplexGeometry.Surface.Normalization.DeltaInvariant
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Curve.Normalization.LocalDefect
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-! # Lifting curve parameters at a defect-one point -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open Module holomorphicGerms LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space X] [T2Space B]
  {S : Set X} {i : B → X}

namespace IsCurveNormalization

/-- At a defect-one point each power at least two of the curve parameter
lifts on every branch to a single ambient germ. -/
theorem lift_parameter_power_of_delta_one (h : IsCurveNormalization E S i)
    (d : finrank ℂ E = 2) (ha : IsAnalyticHypersurface E S)
    (x : X) (hd : h.delta x = 1) (k : ℕ) (hk : 2 ≤ k) :
    ∃ f : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x ∧
      ∀ b, i b = x → f ∘ i =ᶠ[𝓝 b] fun z ↦ curveParameter b z ^ k := by
  classical
  let := (h.finite x).to_subtype
  let := h.finiteDimensional_defect d ha x
  let u (a : ↥(i ⁻¹' {x})) : holomorphicGerms ℂ a.val := parameter a.val ^ k
  have hu : u ∈ Set.range (fiberPullback h.holomorphic x) := by
    apply mem_range_of_parameter_pow_dvd (fun a : ↥(i ⁻¹' {x}) ↦ a.val)
      (fiberPullback h.holomorphic x) 2
    · change h.delta x + h.delta x * h.delta x ≤ 2
      simp [hd]
    · intro a
      exact pow_dvd_pow _ hk
  obtain ⟨v,he⟩ := hu
  obtain ⟨f,hf,rfl⟩ := exists_rep v
  refine ⟨f,hf,?_⟩
  intro b hb
  have hy : pullbackAt h.holomorphic hb (ofFun hf) = u ⟨b,hb⟩ :=
    congrFun he ⟨b,hb⟩
  subst hb
  rw [pullbackAt_rfl,pullback_ofFun] at hy
  apply (ofFun_eq_iff (hf.comp b (h.holomorphic b))
    ((contMDiffAt_curveParameter b).pow k)).mp
  apply Subtype.ext
  change (↑(f ∘ i) : Germ (𝓝 b) ℂ) = (↑((curveParameter b) ^ k) : Germ (𝓝 b) ℂ)
  rw [Germ.coe_pow]
  exact congrArg Subtype.val hy

/-- At a defect-one point, the squares and cubes of the curve parameters
are represented by two ambient holomorphic germs vanishing at the point. -/
theorem lift_parameter_square_cube_of_delta_one (h : IsCurveNormalization E S i)
    (d : finrank ℂ E = 2) (ha : IsAnalyticHypersurface E S)
    (x : X) (hd : h.delta x = 1) :
    ∃ f g : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x ∧
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x ∧ f x = 0 ∧ g x = 0 ∧
      ∀ b, i b = x →
        (f ∘ i =ᶠ[𝓝 b] fun z ↦ curveParameter b z ^ 2) ∧
        (g ∘ i =ᶠ[𝓝 b] fun z ↦ curveParameter b z ^ 3) := by
  obtain ⟨f,hf,hf'⟩ := h.lift_parameter_power_of_delta_one d ha x hd 2 (by omega)
  obtain ⟨g,hg,hg'⟩ := h.lift_parameter_power_of_delta_one d ha x hd 3 (by omega)
  have hx : x ∈ S := ((h.delta_pos_iff d ha x).mp (by omega)).1
  obtain ⟨b,hb⟩ := h.exists_point hx
  have hf0 : f x = 0 := by
    have he := (hf' b hb).self_of_nhds
    simpa [hb] using he
  have hg0 : g x = 0 := by
    have he := (hg' b hb).self_of_nhds
    simpa [hb] using he
  exact ⟨f,g,hf,hg,hf0,hg0,fun b hb ↦ ⟨hf' b hb,hg' b hb⟩⟩

end IsCurveNormalization
end ComplexGeometry
