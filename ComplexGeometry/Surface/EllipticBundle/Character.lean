module

public import ComplexGeometry.Surface.EllipticBundle.Deck
import ComplexGeometry.Torus.EllipticCurve.Lift
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The linear character of the fiber action

An element of the fundamental group translates the base and on every
lifted fiber has the same linear coefficient, a twelfth root of unity.
This character measures the conjugation action on vertical periods.
-/

@[expose] public noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry

private theorem eq_of_continuous_pow_eq_one {D : Type*} [TopologicalSpace D] [PreconnectedSpace D]
    {a : D → ℂ} (ha : Continuous a) {n : ℕ} [NeZero n] (hp : ∀ x, a x ^ n = 1) (x y : D) :
    a x = a y := by
  let S := range (fun z : rootsOfUnity n ℂ ↦ (z.val : ℂ))
  have : Finite S := finite_range _
  have h (x : D) : a x ∈ S := ⟨rootsOfUnity.mkOfPowEq _ (hp x), rootsOfUnity.coe_mkOfPowEq _⟩
  let g : D → S := fun x ↦ ⟨a x, h x⟩
  have hg : Continuous g := ha.subtype_mk _
  have hc := isPreconnected_univ.image g hg.continuousOn
  exact congrArg Subtype.val (show g x = g y from hc.subsingleton
    ⟨x, mem_univ _, rfl⟩ ⟨y, mem_univ _, rfl⟩)

namespace EllipticCoordinates

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]
  {B F : Submodule ℤ ℂ} [DiscreteTopology B] [DiscreteTopology F]
  {f : Y → EllipticQuotient B} (t : EllipticCoordinates E B F f)

/-- Difference at one and zero on a lifted fiber. -/
def slope (g : deck t.proj) (z : ℂ) :=
  (g • (z, (1 : ℂ))).2 - (g • (z, (0 : ℂ))).2

variable [IsZLattice ℝ F]

theorem slope_spec (g : deck t.proj) (z : ℂ) :
    (∀ w : ℂ, (g • (z, w)).2 = t.slope g z * w + (g • (z, (0 : ℂ))).2) ∧
    (∀ w : ℂ, t.slope g z * w ∈ F ↔ w ∈ F) ∧
    (orderOf (t.slope g z) = 1 ∨ orderOf (t.slope g z) = 2 ∨ orderOf (t.slope g z) = 3 ∨
      orderOf (t.slope g z) = 4 ∨ orderOf (t.slope g z) = 6) := by
  let v := (t.displacement g).toAdd.val + z
  have hb : translationProjection B v = translationProjection B z :=
    (translationProjection_eq_iff B).mpr (by simp [v])
  have hv := t.hol v
  rw [hb] at hv
  obtain ⟨a, ha⟩ := (t.hol z).exists_change hv
  let u := fun w : ℂ ↦ (g • (z, w)).2
  have hu : Continuous u := (continuous_const_smul g).comp
    (continuous_const.prodMk continuous_id) |>.snd
  have he (w : ℂ) : translationProjection F (u w) = a (translationProjection F w) := by
    apply hv.injective
    change t.proj (v, u w) = (t.coord v ∘ a) _
    rw [← ha]
    have hx : (v, u w) = g • (z, w) := Prod.ext (t.fst_smul g (z, w)).symm rfl
    rw [hx, deck.proj_smul g]
    rfl
  obtain ⟨c, hc, hL, hn⟩ := affine_of_elliptic_lift F a hu he
  have hs : t.slope g z = c := by
    change u 1 - u 0 = c
    rw [hc 1, mul_one, add_sub_cancel_right]
  rw [hs]
  exact ⟨hc, hL, hn⟩

theorem slope_pow (g : deck t.proj) (z : ℂ) : t.slope g z ^ 12 = 1 := by
  apply orderOf_dvd_iff_pow_eq_one.mp
  rcases (t.slope_spec g z).2.2 with h|h|h|h|h <;> rw [h] <;> decide

theorem slope_eq (g : deck t.proj) (z : ℂ) : t.slope g z = t.slope g 0 := by
  have hc : Continuous (t.slope g) := by
    unfold slope
    fun_prop
  exact eq_of_continuous_pow_eq_one hc (t.slope_pow g) z 0

theorem snd_smul (g : deck t.proj) (x : ℂ × ℂ) :
    (g • x).2 = t.slope g 0 * x.2 + (g • (x.1, (0 : ℂ))).2 := by
  rw [← t.slope_eq g x.1]
  exact (t.slope_spec g x.1).1 x.2

theorem slope_mul (g h : deck t.proj) : t.slope (g * h) 0 = t.slope g 0 * t.slope h 0 := by
  unfold slope
  rw [mul_smul, mul_smul, t.snd_smul g, t.snd_smul g (h • _), t.fst_smul h, t.fst_smul h]
  rw [add_sub_add_right_eq_sub, ← mul_sub]
  rfl

/-- Linear character of the action on the elliptic fiber. -/
def linearCharacter : deck t.proj →* ℂˣ where
  toFun g := (rootsOfUnity.mkOfPowEq _ (t.slope_pow g 0)).val
  map_one' := Units.ext (by
    rw [rootsOfUnity.coe_mkOfPowEq]
    simp [slope])
  map_mul' g h := Units.ext (by simp only [Units.val_mul, rootsOfUnity.coe_mkOfPowEq, t.slope_mul])

theorem linearCharacter_apply (g : deck t.proj) : (t.linearCharacter g : ℂ) = t.slope g 0 :=
  rootsOfUnity.coe_mkOfPowEq (t.slope_pow g 0)

theorem linearCharacter_range_le : t.linearCharacter.range ≤ rootsOfUnity 12 ℂ := by
  rintro _ ⟨g, rfl⟩
  rw [mem_rootsOfUnity', t.linearCharacter_apply]
  exact t.slope_pow g 0

instance finite_range_linearCharacter : Finite t.linearCharacter.range :=
  Finite.of_injective (Subgroup.inclusion t.linearCharacter_range_le)
    (Subgroup.inclusion_injective _)

theorem linearCharacter_vertical (v : Multiplicative F) : t.linearCharacter (t.vertical v) = 1 := by
  apply Units.ext
  rw [t.linearCharacter_apply]
  simp [slope, t.vertical_smul]

theorem conjugate_vertical (g : deck t.proj) (v : Multiplicative F) :
    ∃ w : Multiplicative F, g * t.vertical v = t.vertical w * g ∧
      w.toAdd.val = (t.linearCharacter g : ℂ) * v.toAdd.val := by
  let u := t.slope g 0 * v.toAdd.val
  have hu : u ∈ F := ((t.slope_spec g 0).2.1 v.toAdd.val).mpr v.toAdd.property
  let w : Multiplicative F := Multiplicative.ofAdd ⟨u, hu⟩
  refine ⟨w, ?_, by rw [t.linearCharacter_apply]; rfl⟩
  apply Subtype.ext
  apply Homeomorph.ext
  intro x
  change (g * t.vertical v) • x = (t.vertical w * g) • x
  rw [mul_smul, mul_smul, t.vertical_smul, t.vertical_smul]
  apply Prod.ext
  · simp only [t.fst_smul, Prod.fst_add, zero_add]
  · rw [Prod.snd_add, t.snd_smul, t.snd_smul g x, Prod.snd_add, Prod.fst_add, zero_add,
      mul_add, add_assoc]
    rfl

theorem commute_vertical_of_mem_ker (g : deck t.proj) (hg : t.linearCharacter g = 1)
    (v : Multiplicative F) : Commute g (t.vertical v) := by
  obtain ⟨w, he, hw⟩ := t.conjugate_vertical g v
  have hv : w = v := Multiplicative.ext (Subtype.ext (by simpa only [hg, Units.val_one, one_mul]
    using hw))
  exact hv ▸ he

end EllipticCoordinates

end ComplexGeometry
