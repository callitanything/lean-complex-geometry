module

public import ComplexGeometry.Surface.Kodaira.Group.Powers
import ComplexGeometry.Analysis.Jacobian.TriangularJacobian

/-!
# Triangular affine maps and the Kodaira period groups
-/

@[expose] public noncomputable section

open Function
open scoped ContDiff Manifold

namespace ComplexGeometry

/-- A complex affine map on two lines which preserves the vertical direction.
Both diagonal entries are allowed to vanish. -/
@[ext] structure AffineFiberMap where
  a : ℂ
  b : ℂ
  r : ℂ
  s : ℂ
  t : ℂ

namespace AffineFiberMap

variable (A : AffineFiberMap)

def apply (x : ℂ × ℂ) : ℂ × ℂ := (A.a * x.1 + A.b, A.r * x.2 + (A.s * x.1 + A.t))

theorem contDiff : ContDiff ℂ ∞ A.apply := by unfold apply; fun_prop

theorem jacobian_apply (x : ℂ × ℂ) : jacobian A.apply x = A.a * A.r := by
  exact jacobian_triangular A.a A.b A.r
    (g := fun z ↦ A.s * z + A.t) (z := x) (by fun_prop)

/-- Matching the shear coefficient and the periods on the two quotients. -/
def MapsPeriods (d e : KodairaData) : Prop :=
  A.r * d.c = e.c * star A.a * A.a ∧
  ∀ g : d.Shift, ∃ k : e.Shift, (k.u : ℂ) = A.a * g.u ∧
    e.c * star (k.u : ℂ) * A.b + k.v = A.r * g.v + A.s * g.u

theorem MapsPeriods.respects {A : AffineFiberMap} {d e : KodairaData}
    (h : A.MapsPeriods d e) : d.RespectsPowers e 1 A.apply := by
  intro g
  obtain ⟨k, hu, hv⟩ := h.2 g
  refine ⟨k, fun x ↦ ?_⟩
  rw [pow_one]
  apply Prod.ext <;> simp only [apply, KodairaData.smul_apply, hu, star_mul]
  · ring
  rw [hu, star_mul] at hv
  linear_combination star (g.u : ℂ) * x.1 * h.1 - hv

end AffineFiberMap

end ComplexGeometry
