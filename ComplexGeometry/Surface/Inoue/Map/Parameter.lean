module

public import ComplexGeometry.Surface.Inoue.Basic
public import ComplexGeometry.Surface.Inoue.Upper.Abelianization
public import ComplexGeometry.Surface.Inoue.Upper.Period.PowerSubgroup

/-!
# Changing the complex translation parameter in the positive family
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry

/-- A positive presentation, including a reference value of the parameter. -/
structure InouePlus where
  d : InoueNMatrix
  positive : d.N.det = 1

namespace InouePlus

open UpperAffine

variable (P : InouePlus)

def atParam (u : ℂ) : InoueNMatrix :=
  { P.d with
    t := u
    minus := by rw [P.positive]; norm_num }

theorem param_lattice (u : ℂ) : (P.atParam u).lattice = P.d.lattice := rfl

theorem param_level (u : ℂ) : (P.atParam u).extension.level = P.d.extension.level := rfl

theorem rotation_eq_one (g : P.d.extension.group) : g.val.r = 1 := by
  have hk : P.d.extension.group ≤ rotation.ker := by
    apply sup_le _ (Subgroup.zpowers_le.mpr ?_)
    · exact fun _ h ↦ (P.d.extension.diagonal_eq h).2
    change (P.d.N.det : ℂ) = 1
    rw [P.positive, Int.cast_one]
  exact hk g.property

def degree (g : P.d.extension.group) : ℤ := (P.d.extension.exponent g).toAdd

theorem degree_mul (g h : P.d.extension.group) : P.degree (g * h) = P.degree g + P.degree h := by
  simp [degree]

theorem degree_level (l : P.d.extension.level) : P.degree (P.d.extension.inclusion l) = 0 := by
  have h : P.d.extension.inclusion l ∈ P.d.extension.exponent.ker := by
    rw [P.d.extension.ker_exponent]
    exact ⟨l, rfl⟩
  exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp h)

theorem degree_step : P.degree P.d.extension.stepLift = 1 := P.d.extension.exponent_stepLift

def deform (u : ℂ) : P.d.extension.group →* UpperAffine where
  toFun g := {g.val with t := g.val.t + P.degree g * (u - P.d.t)}
  map_one' := by
    apply UpperAffine.ext <;> simp [degree]
  map_mul' g h := by
    apply UpperAffine.ext <;> simp [P.degree_mul, P.rotation_eq_one]
    ring

private theorem deform_t (u : ℂ) (g : P.d.extension.group) :
    (P.deform u g).t = g.val.t + P.degree g * (u - P.d.t) := rfl

private theorem deform_level (u : ℂ) (l : P.d.extension.level) :
    P.deform u (P.d.extension.inclusion l) = l.val := by
  apply UpperAffine.ext <;> try rfl
  rw [P.deform_t, P.degree_level]
  simp
  rfl

private theorem deform_step (u : ℂ) :
    P.deform u P.d.extension.stepLift = (P.atParam u).step := by
  apply UpperAffine.ext <;> try rfl
  rw [P.deform_t, P.degree_step]
  change P.d.t + ((1 : ℤ) : ℂ) * (u - P.d.t) = u
  simp

theorem deform_range (u : ℂ) : (P.deform u).range = (P.atParam u).extension.group := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    obtain ⟨l, hl, k, hk⟩ := P.d.extension.normal_form g.val g.property
    let v : P.d.extension.level := ⟨l, hl⟩
    have he : g = P.d.extension.inclusion v * P.d.extension.stepLift ^ k := Subtype.ext hk
    rw [he, map_mul, map_zpow, P.deform_level, P.deform_step]
    apply Subgroup.mul_mem
    · exact (P.atParam u).extension.le_group hl
    exact Subgroup.zpow_mem _ (P.atParam u).extension.step_mem _
  apply sup_le _ (Subgroup.zpowers_le.mpr (show (P.atParam u).step ∈ (P.deform u).range from
    ⟨_, P.deform_step u⟩))
  intro g hg
  exact ⟨_, P.deform_level u ⟨g, hg⟩⟩

end InouePlus

end ComplexGeometry
