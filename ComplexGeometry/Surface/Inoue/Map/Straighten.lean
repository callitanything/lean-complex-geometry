module

public import ComplexGeometry.Surface.Inoue.Family.FamilyAction
public import ComplexGeometry.Topology.GroupAction.Orbit.ProductOrbit
import ComplexGeometry.Surface.Inoue.Upper.Period.PowerSubgroup

/-!
# Removing the parameter topologically by logarithmic height

This conjugacy is used for compactness and properness. The complex structure
on the total space will come from the holomorphic group action.
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry.InouePlus

open InouePlane UpperAffine

variable (P : InouePlus)

theorem time_smul (g : P.d.extension.group) (x : InouePlane) :
    P.d.extension.time (g • x) = P.d.extension.time x + P.degree g := by
  obtain ⟨l, hl, he⟩ := P.d.extension.exponent_normal_form g
  rw [← P.d.extension.time_zpow]
  unfold UpperExtension.time
  change Real.log (height (g.val • x)) / _ = _
  rw [he, mul_smul, height_smul, (P.d.extension.diagonal_eq hl).1, one_mul]
  rfl

def move (z : InouePlane × ℂ) (c : ℂ) : InouePlane × ℂ :=
  (⟨(z.1.val.1, z.1.val.2 + c), z.1.property⟩, z.2)

theorem move_move (z : InouePlane × ℂ) (c b : ℂ) :
    move (move z c) b = move z (c + b) := by simp [move, add_assoc]

theorem move_zero (z : InouePlane × ℂ) : move z 0 = z := by simp [move]

@[fun_prop] theorem continuous_move : Continuous (Function.uncurry move) := by
  unfold Function.uncurry move
  fun_prop

def correction (z : InouePlane × ℂ) := (P.d.extension.time z.1 : ℂ) * (z.2 - P.d.t)

@[fun_prop] theorem continuous_correction : Continuous P.correction :=
  (Complex.continuous_ofReal.comp (P.d.extension.continuous_time.comp continuous_fst)).mul
    (continuous_snd.sub continuous_const)

theorem correction_move (z : InouePlane × ℂ) (c : ℂ) : P.correction (move z c) = P.correction z :=
  rfl

def straighten : InouePlane × ℂ ≃ₜ InouePlane × ℂ where
  toFun z := move z (-P.correction z)
  invFun z := move z (P.correction z)
  left_inv z := by dsimp only; rw [P.correction_move, move_move, neg_add_cancel, move_zero]
  right_inv z := by dsimp only; rw [P.correction_move, move_move, add_neg_cancel, move_zero]
  continuous_toFun := continuous_move.comp (continuous_id.prodMk P.continuous_correction.neg)
  continuous_invFun := continuous_move.comp (continuous_id.prodMk P.continuous_correction)

theorem correction_smul (g : P.FamilyGroup) (z : InouePlane × ℂ) :
    P.correction (g • z) = P.correction z + P.degree (P.reference g) * (z.2 - P.d.t) := by
  change (P.d.extension.time (P.reference g • z.1) : ℂ) * (z.2 - P.d.t) = _
  rw [P.time_smul, Complex.ofReal_add, Complex.ofReal_intCast, add_mul]
  rfl

theorem straighten_smul (g : P.FamilyGroup) (z : InouePlane × ℂ) :
    P.straighten (g • z) = (P.reference g • (P.straighten z).1, (P.straighten z).2) := by
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change (g • z).1.val.2 + -P.correction (g • z) =
    ((P.reference g).val • (move z (-P.correction z)).1).val.2
  have h := P.smul_second g z.1 z.2
  rw [P.correction_smul]
  change (g • (z.1, z.2)).1.val.2 + _ = _
  rw [h]
  change ((P.reference g).val • z.1).val.2 + _ + _ = _
  simp only [move, val_smul, affine, AffineFiberMap.apply, P.rotation_eq_one]
  ring

abbrev Total := MulAction.orbitRel.Quotient P.FamilyGroup (InouePlane × ℂ)

abbrev proj : InouePlane × ℂ → P.Total := orbitProjection P.FamilyGroup

instance free : IsCancelSMul P.FamilyGroup (InouePlane × ℂ) :=
  (product_orbit_of_conjugacy P.reference P.straighten P.straighten_smul).1

instance proper : ProperlyDiscontinuousSMul P.FamilyGroup (InouePlane × ℂ) :=
  (product_orbit_of_conjugacy P.reference P.straighten P.straighten_smul).2.1

def trivialization : P.Total ≃ₜ P.d.Surface × ℂ :=
  (product_orbit_of_conjugacy P.reference P.straighten P.straighten_smul).2.2.choose

theorem trivialization_proj (z : InouePlane × ℂ) :
    P.trivialization (P.proj z) = (P.d.proj (P.straighten z).1, z.2) :=
  (product_orbit_of_conjugacy P.reference P.straighten P.straighten_smul).2.2.choose_spec z

end ComplexGeometry.InouePlus
