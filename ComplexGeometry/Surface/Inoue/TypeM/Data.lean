module

public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.LevelLattice
public import ComplexGeometry.Surface.Inoue.Upper.Family.Extension

/-!
# The translation lattice in Inoue's first family

The lattice is given in eigenvector coordinates. In any integral basis
its transformation is represented by the unimodular matrix in the
usual presentation.
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

structure InoueMData where
  L : Submodule ℤ (ℝ × ℂ)
  [discrete : DiscreteTopology L]
  [full : IsZLattice ℝ L]
  a : ℝ
  b : ℂ
  expands : 1 < a
  nonreal : b.im ≠ 0
  volume : a * ‖b‖ ^ 2 = 1
  stable : ∀ x : ℝ × ℂ, (a * x.1, b * x.2) ∈ L ↔ x ∈ L

attribute [instance] InoueMData.discrete InoueMData.full

namespace InoueMData

open UpperAffine

variable (d : InoueMData)

theorem pos : 0 < d.a := one_pos.trans d.expands

theorem b_ne : d.b ≠ 0 := fun h ↦ d.nonreal (by rw [h]; rfl)

def action : d.L →+ d.L where
  toFun x := ⟨(d.a * x.val.1, d.b * x.val.2), (d.stable x).mpr x.property⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp [mul_add])

theorem action_surjective : Surjective d.action := by
  intro x
  let z := (d.a⁻¹ * x.val.1, d.b⁻¹ * x.val.2)
  have he : (d.a * z.1, d.b * z.2) = x.val := by simp [z, d.pos.ne', d.b_ne]
  have hz := (d.stable z).mp (he.symm ▸ x.property)
  exact ⟨⟨z, hz⟩, Subtype.ext he⟩

def translation : Multiplicative d.L →* UpperAffine where
  toFun l := shift l.toAdd.val.1 0 l.toAdd.val.2
  map_one' := rfl
  map_mul' x y := by
    change shift (x.toAdd.val.1 + y.toAdd.val.1) 0 (x.toAdd.val.2 + y.toAdd.val.2) =
      shift x.toAdd.val.1 0 x.toAdd.val.2 * shift y.toAdd.val.1 0 y.toAdd.val.2
    apply UpperAffine.ext <;> simp [shift, add_comm]

theorem translation_injective : Injective d.translation := by
  intro l k h
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg UpperAffine.b h
  exact congrArg UpperAffine.t h

def step := scale d.a d.b 0 d.pos d.b_ne

theorem step_mem : d.step ∈ volumeGroup 1 := by
  change ‖(d.a : ℂ) * d.b‖ ^ 2 = d.a ^ 1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos d.pos, mul_pow,
    sq, mul_assoc, d.volume, mul_one, pow_one]

theorem conjugation (l : d.L) :
    d.step * d.translation (.ofAdd l) = d.translation (.ofAdd (d.action l)) * d.step := by
  apply UpperAffine.ext <;> simp [step, translation, action, scale, shift]

theorem normalizes :
    d.step ∈ Subgroup.normalizer (d.translation.range : Set UpperAffine) := by
  apply normalizes_of_equivariant d.translation.range (fun l ↦ d.translation (.ofAdd l))
    _ d.step d.action d.action_surjective d.conjugation
  exact Multiplicative.ofAdd.surjective.range_comp d.translation

def extension : UpperExtension where
  level := d.translation.range
  step := d.step
  unit := by
    rintro _ ⟨l, rfl⟩
    exact (mem_diagonal_ker _).mpr ⟨rfl, rfl⟩
  period := by
    obtain ⟨l, hl⟩ := exists_real_period d.L
    exact ⟨_, ⟨.ofAdd l, rfl⟩, hl⟩
  expands := d.expands
  centered := rfl
  normalizes := d.normalizes
  weight := ⟨1, by decide, d.step_mem⟩

end InoueMData

end ComplexGeometry
