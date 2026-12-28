module

public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealUpperAffine
public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.UpperAffine
public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealCharacters

/-!
# Real affine actions and their dilation characters
-/

@[expose] public noncomputable section

namespace ComplexGeometry

namespace RealUpperAffine

@[simp] theorem one_a : (1 : RealUpperAffine).a = 1 := rfl
@[simp] theorem one_b : (1 : RealUpperAffine).b = 0 := rfl
@[simp] theorem mul_a (g h : RealUpperAffine) : (g * h).a = g.a * h.a := rfl
@[simp] theorem mul_b (g h : RealUpperAffine) : (g * h).b = g.a * h.b + g.b := rfl
@[simp] theorem inv_a (g : RealUpperAffine) : (g⁻¹).a = g.a⁻¹ := rfl
@[simp] theorem inv_b (g : RealUpperAffine) : (g⁻¹).b = -(g.a⁻¹ * g.b) := rfl

variable {G : Type*} [Group G]

def logSlope (ρ : G →* RealUpperAffine) : RealCharacters G where
  toFun g := Real.log (ρ g.toMul).a
  map_zero' := by change Real.log (ρ 1).a = _; simp
  map_add' g h := by
    change Real.log (ρ (g.toMul * h.toMul)).a = Real.log (ρ g.toMul).a + Real.log (ρ h.toMul).a
    rw [map_mul, mul_a, Real.log_mul (ρ _).pos.ne' (ρ _).pos.ne']

/-- The displacement character when the action is by translations. -/
def displacement (ρ : G →* RealUpperAffine) (h : ∀ g, (ρ g).a = 1) :
    RealCharacters G where
  toFun g := (ρ g.toMul).b
  map_zero' := by change (ρ 1).b = _; simp
  map_add' g k := by
    change (ρ (g.toMul * k.toMul)).b = (ρ g.toMul).b + (ρ k.toMul).b
    rw [map_mul, mul_b, h, one_mul, add_comm]

def HasTranslation (ρ : G →* RealUpperAffine) : Prop :=
  ∃ g, (ρ g).a = 1 ∧ (ρ g).b ≠ 0

end RealUpperAffine

/-- The action on the first coordinate of the universal cover. -/
def UpperAffine.horizontal : UpperAffine →* RealUpperAffine where
  toFun g := ⟨g.a,g.b,g.pos⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def UpperAffine.projection (H : Subgroup UpperAffine) : H →* RealUpperAffine :=
  UpperAffine.horizontal.comp H.subtype

end ComplexGeometry
