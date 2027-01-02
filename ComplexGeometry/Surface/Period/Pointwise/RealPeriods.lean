module

import ComplexGeometry.Surface.Period.Potential.Scaling
import ComplexGeometry.Surface.Period.Pointwise.Strictness
import ComplexGeometry.Surface.Period.Trace.ComparisonTheorem
import ComplexGeometry.Sheaf.Comparison.Real.NonrealClass
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Period.Pointwise.Integral
public import ComplexGeometry.Topology.Betti.Basic
public import TauCeti.Geometry.Manifold.DeRham.Basic
import ComplexGeometry.Surface.Period.Pointwise.Support
import ComplexGeometry.Surface.Period.Potential.ClosedCurvature
import ComplexGeometry.Surface.Period.Potential.Curvature
import ComplexGeometry.Surface.Period.Potential.RealDC
import ComplexGeometry.Surface.Period.Trace.IndexCriterion
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import ComplexGeometry.Surface.Period.Pointwise.Nonpositive

/-!
# Real periods in the presence of a positive form
-/

@[expose] public noncomputable section

open ContinuousAlternatingMap Complex Module TauCeti ComplexGeometry
open scoped ContDiff Manifold TauCeti.ComplexManifold
namespace ComplexGeometry.SurfaceAnalysis.Pointwise
open ComplexGeometry.SurfaceAnalysis.Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M]

local notation "J" => 𝓘(ℝ,E)
local notation "Two" => SmoothForm J M ℝ 2
local notation "One" => SmoothForm J M ℝ 1
local notation "Z" => closedForms J M 2
local notation "D" => mextDerivₗ J (F:=ℝ) 1
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable (h : finrank ℂ E = 2)

theorem positive_shift {β : Two} (hβ : β ∈ Z)
    (a : ℝ) (η : One) :
    integrated M h (a • β + D η) (a • β + D η) = a ^ 2 * integrated M h β β := by
  have ha := (closedForms J M 2).smul_mem a hβ
  rw [shift_pair h ha ha]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

theorem full_periods_of_positive [ConnectedSpace M] {β : Two} (hβ : β ∈ Z)
    (hi : ∀ x, Invariant (E:=E) (β.val x))
    (hp : 0 < integrated M h β β) :
    ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ≤ firstBettiNumber M := by
  by_contra! hn
  obtain ⟨U,-,hc,w,hw,hnot⟩ := exists_nonreal_holomorphicCechClass hn
  obtain ⟨t⟩ := exists_split hc hw
  obtain ⟨ξ,-,ht⟩ := t.global_defect hc
  obtain ⟨k,g,hg⟩ := exists_family (E:=E) (M:=M)
  have htr := traces_of_index g h hg (scalar_index_zero g h hg)
  have hj : ∀ x, Invariant (E:=E) ((D ξ).val x) := by
    rw [mextDerivₗ_apply]
    exact (ht.regularity hc).2.2
  have hfree : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → ∀ u : M → ℝ, ContMDiff J 𝓘(ℝ,ℝ) ∞ u →
      a • β.val + b • (D ξ).val + (2 : ℝ) • ddbarForm E u ≠ 0 := by
    intro a b hab u hu hz
    obtain ⟨δ,-,hd⟩ := exists_real_dC hu
    have hz' : a • β + D (b • ξ + δ) = 0 := by
      apply Subtype.ext
      rw [map_add,map_smul]
      simpa only [Submodule.coe_add,Submodule.coe_smul_of_tower,Submodule.coe_zero,
        mextDerivₗ_apply,hd,add_assoc] using hz
    have hh := positive_shift h hβ a (b • ξ + δ)
    rw [hz',_root_.map_zero] at hh
    have ha : a = 0 := by
      by_contra h'
      exact (mul_pos (sq_pos_of_ne_zero h') hp).ne hh
    subst a
    have hp' : LocalPotential t.toIm t.toIm 0 b :=
      local_potential_of_ddbar hc ht ht hu (by simpa only [zero_smul,zero_add,mextDerivₗ_apply] using hz)
    exact (hab.resolve_left (not_not_intro rfl)) (scalar_of_localPotential hc hw hnot hp')
  obtain ⟨a,b,-,hneg⟩ := integrated_strict h hβ (derivative_closed ξ) hi hj (values g) hg htr hfree
  have he := positive_shift h hβ a (b • ξ)
  rw [map_smul] at he
  rw [he] at hneg
  exact (mul_nonneg (sq_nonneg a) hp.le).not_gt hneg

end ComplexGeometry.SurfaceAnalysis.Pointwise
