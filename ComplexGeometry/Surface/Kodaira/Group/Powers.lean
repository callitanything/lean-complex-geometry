module

public import ComplexGeometry.Surface.Kodaira.Group.Data

/-!
# Periods on a finite-index subgroup of an affine period group
-/

@[expose] public noncomputable section

namespace ComplexGeometry.KodairaData

variable {d e : KodairaData}

def vertical (d : KodairaData) (v : d.fibre) : d.Shift :=
  ⟨0, v, d.fibre.sub_mem v.property d.q_zero⟩

theorem pow_u (g : d.Shift) (n : ℕ) : (g ^ n).u = n • g.u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_u, ih, succ_nsmul]

theorem pow_lift_u (u : d.base) (n : ℕ) :
    ((d.lift u ^ n).u : ℂ) = n • (u : ℂ) := by
  rw [pow_u]
  simp [lift]

theorem pow_vertical_smul (v : d.fibre) (n : ℕ) (x : ℂ × ℂ) :
    d.vertical v ^ n • x = (x.1, x.2 + n • (v : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, ih, smul_apply]
    simp [vertical, add_mul, add_assoc]

/-- Equivariance for all powers of one fixed positive exponent suffices.
The target period for each source transformation is independent of the point. -/
def RespectsPowers (d e : KodairaData) (n : ℕ) (f : ℂ × ℂ → ℂ × ℂ) : Prop :=
  ∀ g : d.Shift, ∃ k : e.Shift, ∀ x, f (g ^ n • x) = k • f x

end ComplexGeometry.KodairaData
