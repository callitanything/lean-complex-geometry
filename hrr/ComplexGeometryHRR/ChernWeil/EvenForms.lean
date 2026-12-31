module

public import ComplexGeometryHRR.ChernWeil.TraceForm
public import Mathlib.Algebra.DirectSum.Ring

/-!
# The commutative ring of forms of even degree

The complex-valued smooth forms of even degree on a manifold form a commutative graded ring for the
exterior product.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open TauCeti
open scoped Manifold ContDiff

variable {F H N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 2 N]
  {k l m : ℕ}

theorem castForm_heq {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (h : k = l)
    (φ : SmoothForm I N W k) : HEq (castForm h φ) φ := by
  subst h
  rfl

theorem mulForm_heq {k' l' : ℕ} (hk : k = k') (hl : l = l') {φ : SmoothForm I N ℂ k}
    {φ' : SmoothForm I N ℂ k'} {ψ : SmoothForm I N ℂ l} {ψ' : SmoothForm I N ℂ l'} (h : HEq φ φ')
    (h' : HEq ψ ψ') : HEq (mulForm φ ψ) (mulForm φ' ψ') := by
  subst hk
  subst hl
  cases eq_of_heq h
  cases eq_of_heq h'
  rfl

/-- The constant function one. -/
def unitForm : SmoothForm I N ℂ 0 := SmoothForm.ofFunction (ContMDiffMap.const 1)

theorem unitForm_mul (φ : SmoothForm I N ℂ k) :
    castForm (Nat.zero_add k) (mulForm unitForm φ) = φ := by
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  rw [SmoothForm.cast_apply]
  refine (mulForm_zero_left_apply unitForm φ x _).trans ?_
  have h1 : (unitForm (I := I) (N := N)).val x 0 = 1 :=
    congrFun (SmoothForm.ofFunction_apply_zero _) x
  rw [h1, one_mul]
  rfl

theorem mul_unitForm (φ : SmoothForm I N ℂ k) : mulForm φ unitForm = φ := by
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  refine (mulForm_zero_right_apply unitForm φ x v).trans ?_
  have h1 : (unitForm (I := I) (N := N)).val x 0 = 1 :=
    congrFun (SmoothForm.ofFunction_apply_zero _) x
  rw [h1, mul_one]

/-- Forms of even degree commute. -/
theorem mulForm_comm_even (h : Even (k * l)) (φ : SmoothForm I N ℂ k) (ψ : SmoothForm I N ℂ l) :
    mulForm φ ψ = castForm (Nat.add_comm l k) (mulForm ψ φ) := by
  have hi {q : ℕ} (θ : SmoothForm I N ℂ q) :
      SmoothForm.mapCoeff (ContinuousLinearMap.id ℝ ℂ) θ = θ := by
    refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    rfl
  have ht := trace_mulForm_comm (ContinuousLinearMap.id ℝ ℂ) (fun a b ↦ mul_comm a b) h φ ψ
  rwa [hi, hi] at ht

scoped instance evenFormsGMul : GradedMonoid.GMul fun k : ℕ ↦ SmoothForm I N ℂ (2 * k) where
  mul {i j} φ ψ := castForm (Nat.mul_add 2 i j).symm (mulForm φ ψ)

scoped instance evenFormsGOne : GradedMonoid.GOne fun k : ℕ ↦ SmoothForm I N ℂ (2 * k) where
  one := unitForm

scoped instance evenFormsGCommMonoid :
    GradedMonoid.GCommMonoid fun k : ℕ ↦ SmoothForm I N ℂ (2 * k) where
  one_mul := by
    rintro ⟨p, a⟩
    refine Sigma.ext (Nat.zero_add p) ((castForm_heq _ _).trans ?_)
    exact (castForm_heq (Nat.zero_add (2 * p)) _).symm.trans (heq_of_eq (unitForm_mul a))
  mul_one := by
    rintro ⟨p, a⟩
    exact Sigma.ext (Nat.add_zero p) ((castForm_heq _ _).trans (heq_of_eq (mul_unitForm a)))
  mul_assoc := by
    rintro ⟨p, a⟩ ⟨q, b⟩ ⟨r, c⟩
    refine Sigma.ext (Nat.add_assoc p q r) ((castForm_heq _ _).trans ?_)
    refine (mulForm_heq (Nat.mul_add 2 p q) rfl (castForm_heq _ _) HEq.rfl).trans ?_
    refine HEq.trans ?_ ((castForm_heq _ _).trans
      (mulForm_heq rfl (Nat.mul_add 2 q r) HEq.rfl (castForm_heq _ _))).symm
    exact (heq_of_eq (mulForm_assoc a b c)).trans (castForm_heq _ _)
  mul_comm := by
    rintro ⟨p, a⟩ ⟨q, b⟩
    refine Sigma.ext (Nat.add_comm p q) ((castForm_heq _ _).trans ?_)
    refine HEq.trans ?_ (castForm_heq _ _).symm
    exact (heq_of_eq (mulForm_comm_even ((even_two_mul p).mul_right _) a b)).trans
      (castForm_heq _ _)

scoped instance evenFormsGCommRing : DirectSum.GCommRing fun k : ℕ ↦ SmoothForm I N ℂ (2 * k) where
  mul_zero a := by
    change castForm _ (mulForm a 0) = 0
    rw [map_zero, map_zero]
  zero_mul b := by
    change castForm _ (mulForm 0 b) = 0
    rw [map_zero, LinearMap.zero_apply, map_zero]
  mul_add a b c := by
    change castForm _ (mulForm a (b + c)) = _
    rw [map_add, map_add]
    rfl
  add_mul a b c := by
    change castForm _ (mulForm (a + b) c) = _
    rw [map_add, LinearMap.add_apply, map_add]
    rfl
  natCast n := n • unitForm
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n
  intCast n := n • unitForm
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n

variable (N I) in
/-- The commutative ring of smooth complex-valued forms of even degree. -/
def EvenForms : Type := DirectSum ℕ fun k ↦ SmoothForm I N ℂ (2 * k)

instance : CommRing (EvenForms N I) :=
  inferInstanceAs (CommRing (DirectSum ℕ fun k ↦ SmoothForm I N ℂ (2 * k)))

/-- A form of degree `2k` as an element of the ring. -/
def evenOf (k : ℕ) : SmoothForm I N ℂ (2 * k) →+ EvenForms N I where
  toFun φ := DirectSum.of (fun k ↦ SmoothForm I N ℂ (2 * k)) k φ
  map_zero' := map_zero (DirectSum.of (fun k ↦ SmoothForm I N ℂ (2 * k)) k)
  map_add' := map_add (DirectSum.of (fun k ↦ SmoothForm I N ℂ (2 * k)) k)

/-- The part of degree `2k` of an element of the ring. -/
def evenPart (k : ℕ) : EvenForms N I →+ SmoothForm I N ℂ (2 * k) where
  toFun φ := DFinsupp.evalAddMonoidHom (β := fun k ↦ SmoothForm I N ℂ (2 * k)) k φ
  map_zero' := map_zero (DFinsupp.evalAddMonoidHom (β := fun k ↦ SmoothForm I N ℂ (2 * k)) k)
  map_add' := map_add (DFinsupp.evalAddMonoidHom (β := fun k ↦ SmoothForm I N ℂ (2 * k)) k)

theorem evenPart_evenOf_same (k : ℕ) (φ : SmoothForm I N ℂ (2 * k)) :
    evenPart k (evenOf k φ) = φ :=
  DirectSum.of_eq_same (β := fun k ↦ SmoothForm I N ℂ (2 * k)) k φ

theorem evenPart_evenOf_ne {j k : ℕ} (h : k ≠ j) (φ : SmoothForm I N ℂ (2 * j)) :
    evenPart k (evenOf j φ) = 0 :=
  DirectSum.of_eq_of_ne (β := fun k ↦ SmoothForm I N ℂ (2 * k)) j k φ h

theorem evenForms_gMul (p q : ℕ) (φ : SmoothForm I N ℂ (2 * p)) (ψ : SmoothForm I N ℂ (2 * q)) :
    GradedMonoid.GMul.mul (A := fun k : ℕ ↦ SmoothForm I N ℂ (2 * k)) φ ψ =
      castForm (Nat.mul_add 2 p q).symm (mulForm φ ψ) := rfl

theorem evenOf_mul (p q : ℕ) (φ : SmoothForm I N ℂ (2 * p)) (ψ : SmoothForm I N ℂ (2 * q)) :
    evenOf p φ * evenOf q ψ = evenOf (p + q) (castForm (Nat.mul_add 2 p q).symm (mulForm φ ψ)) := by
  rw [← evenForms_gMul]
  exact DirectSum.of_mul_of (A := fun k : ℕ ↦ SmoothForm I N ℂ (2 * k)) φ ψ

theorem evenOf_one : evenOf (I := I) (N := N) 0 unitForm = 1 := rfl

theorem evenOf_cast (h : k = l) (h' : 2 * k = 2 * l) (φ : SmoothForm I N ℂ (2 * k)) :
    evenOf l (castForm h' φ) = evenOf k φ := by
  subst h
  rfl

theorem evenOf_injective (k : ℕ) : Function.Injective (evenOf (I := I) (N := N) k) :=
  Function.LeftInverse.injective (evenPart_evenOf_same k)

/-- Positive integers can be canceled in the ring. -/
theorem evenForms_nsmul_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective fun φ : EvenForms N I ↦ n • φ := by
  intro φ ψ h
  refine DFinsupp.ext fun k ↦ ?_
  have hk := congrArg (evenPart k) h
  simp only [map_nsmul] at hk
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at hk
  exact smul_right_injective _ (Nat.cast_ne_zero.mpr hn) hk

end IndexInterop.ChernWeil
