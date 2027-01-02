module

import ComplexGeometry.Algebra.GroupExtension.Cyclic.CyclicAbelianization
public import ComplexGeometry.Surface.Inoue.Upper.Family.Extension
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology
import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Recovering integral homology from the period group and conjugation
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry.UpperExtension

variable (d : UpperExtension)

def stepLift : d.group := ⟨d.step, d.step_mem⟩

theorem exponent_stepLift : (d.exponent d.stepLift).toAdd = 1 := by
  apply (zpow_right_strictMono₀ d.expands).injective
  exact (d.pow_exponent d.stepLift).trans (zpow_one _).symm

def ab : d.level →* Group.Abelianization d.group := Group.Abelianization.of.comp d.inclusion

theorem ab_eq_of_step {x y : d.level} (h : d.step * x.val = y.val * d.step) :
    d.ab x = d.ab y := by
  have he : d.stepLift * d.inclusion x = d.inclusion y * d.stepLift := Subtype.ext h
  have hg := congrArg (Group.Abelianization.of (G := d.group)) he
  rw [map_mul, map_mul, mul_comm _ (Group.Abelianization.of d.stepLift)] at hg
  exact mul_left_cancel hg

theorem firstHomology_of_periods {A Y : Type*} [AddCommGroup A] [TopologicalSpace Y]
    {p : InouePlane → Y} (hc : IsQuotientCoveringMap p d.group)
    (q : d.level →* Multiplicative A) (hq : Surjective q)
    (hinv : ∀ x : d.level, ∃ y : d.level, q y = q x ∧ d.step * x.val = y.val * d.step)
    (hk : q.ker ≤ d.ab.ker) :
    Nonempty (FirstHomology Y ≃+ ℤ × A) := by
  have : PathConnectedSpace Y := hc.surjective.pathConnectedSpace hc.continuous
  let y := p InouePlane.base
  obtain ⟨e⟩ := InouePlane.fundamentalGroup hc y
  have hi : Injective d.inclusion := Subgroup.inclusion_injective _
  have hc' (x : d.level) (hx : x ∈ q.ker) : d.inclusion x ∈ commutator d.group := by
    rw [← Group.Abelianization.ker_of]
    exact hk hx
  have hn (x : d.level) :
      ∃ z : d.level, q z = q x ∧ d.stepLift * d.inclusion x = d.inclusion z * d.stepLift := by
    obtain ⟨z, hz, h⟩ := hinv x
    exact ⟨z, hz, Subtype.ext h⟩
  obtain ⟨f, hf, _⟩ := exists_cyclic_abelianization d.inclusion hi d.exponent d.ker_exponent
    d.stepLift d.exponent_stepLift q hq hn hc'
  exact ⟨(firstHomologyEquivAbelianization y).trans
    (MulEquiv.toAdditiveLeft (hf.comp_mulEquiv e).mulEquiv)⟩

end ComplexGeometry.UpperExtension
