module

import ComplexGeometry.Algebra.Lattice.Complex.ProductLattice
import ComplexGeometry.Analysis.Jacobian.TriangularJacobian
public import ComplexGeometry.Analysis.PuncturedSpace.Hopf
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Generators on a product of elliptic curves

Both generators translate the first factor. On the second factor they
are a rotation and a translation fixed by that rotation. Independence
in the first factor gives freeness. The period in the second factor
makes the action on that factor faithful.
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry

/-- Affine lifts of two generators, with exact periods on the factors. -/
structure BiellipticData (n m : ℕ) where
  base : Submodule ℤ ℂ
  fiber : Submodule ℤ ℂ
  [baseDiscrete : DiscreteTopology base]
  [fiberDiscrete : DiscreteTopology fiber]
  [baseFull : IsZLattice ℝ base]
  [fiberFull : IsZLattice ℝ fiber]
  b : ℂ
  u : ℂ
  v : ℂ
  c : ℂ
  nontrivial : 1 < n
  positive : 0 < m
  primitive : IsPrimitiveRoot c n
  preserves : ∀ w ∈ fiber, c * w ∈ fiber
  fixed : c * v - v ∈ fiber
  independent : ∀ k l : ℕ, k • b + l • u ∈ base ↔ n ∣ k ∧ m ∣ l
  period : ∀ l : ℕ, l • v ∈ fiber ↔ m ∣ l

attribute [instance] BiellipticData.baseDiscrete BiellipticData.fiberDiscrete
  BiellipticData.baseFull BiellipticData.fiberFull

namespace BiellipticData

variable {n m : ℕ} (d : BiellipticData n m)

abbrev lattice : Submodule ℤ (ℂ × ℂ) := d.base.prod d.fiber

instance discrete : DiscreteTopology d.lattice := discrete_product_lattice _ _
instance full : IsZLattice ℝ d.lattice := isZLattice_prod _ _

def rotate (x : ℂ × ℂ) := (x.1 + d.b, d.c * x.2)

def shift (x : ℂ × ℂ) := (x.1 + d.u, x.2 + d.v)

def transform (k l : ℕ) (x : ℂ × ℂ) : ℂ × ℂ :=
  (x.1 + k • d.b + l • d.u, d.c ^ k * x.2 + l • d.v)

/-- The relation on the plane before taking either quotient. -/
def Related (x y : ℂ × ℂ) : Prop :=
  ∃ k l : ℕ, d.transform k l x - y ∈ d.lattice

theorem rotate_iterate (k : ℕ) (x : ℂ × ℂ) :
    d.rotate^[k] x = (x.1 + k • d.b, d.c ^ k * x.2) := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply', ih]; simp only [rotate, succ_nsmul, pow_succ', mul_assoc, add_assoc]

theorem shift_iterate (l : ℕ) (x : ℂ × ℂ) :
    d.shift^[l] x = (x.1 + l • d.u, x.2 + l • d.v) := by
  induction l with
  | zero => simp
  | succ l ih => rw [iterate_succ_apply', ih]; simp only [shift, succ_nsmul, add_assoc]

theorem transform_eq (k l : ℕ) (x : ℂ × ℂ) : d.transform k l x = d.shift^[l] (d.rotate^[k] x) := by
  rw [d.shift_iterate, d.rotate_iterate]
  rfl

theorem transform_fixed_iff (k l : ℕ) (x : ℂ × ℂ) :
    d.transform k l x - x ∈ d.lattice ↔ n ∣ k ∧ m ∣ l := by
  simp only [transform, lattice, Submodule.mem_prod, Prod.fst_sub, Prod.snd_sub,
    add_assoc, add_sub_cancel_left, d.independent]
  refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
  obtain ⟨a, ha⟩ := h.1
  rw [ha, pow_mul, d.primitive.pow_eq_one, one_pow, one_mul, add_sub_cancel_left]
  exact (d.period l).mpr h.2

theorem rotate_respects (x y : ℂ × ℂ) (h : x - y ∈ d.lattice) :
    d.rotate x - d.rotate y ∈ d.lattice := by
  simp only [rotate, lattice, Submodule.mem_prod, Prod.fst_sub, Prod.snd_sub,
    add_sub_add_right_eq_sub, ← mul_sub] at *
  exact ⟨h.1, d.preserves _ h.2⟩

theorem shift_respects (x y : ℂ × ℂ) (h : x - y ∈ d.lattice) :
    d.shift x - d.shift y ∈ d.lattice := by
  simpa only [shift, lattice, Submodule.mem_prod, Prod.fst_sub, Prod.snd_sub,
    add_sub_add_right_eq_sub] using h

theorem commute_mod (x : ℂ × ℂ) : d.rotate (d.shift x) - d.shift (d.rotate x) ∈ d.lattice := by
  simp only [rotate, shift, lattice, Submodule.mem_prod, Prod.fst_sub, Prod.snd_sub, mul_add,
    add_sub_add_left_eq_sub, add_right_comm x.1 d.u d.b, sub_self]
  exact ⟨d.base.zero_mem, d.fixed⟩

theorem jacobian_rotate (x : ℂ × ℂ) : jacobian d.rotate x = d.c := by
  unfold rotate
  simpa only [one_mul, add_zero] using
    jacobian_triangular 1 d.b d.c (z := x) (g := fun _ ↦ 0) (differentiableAt_const _)

theorem jacobian_shift (x : ℂ × ℂ) : jacobian d.shift x = 1 := by
  unfold shift
  simpa only [one_mul] using
    jacobian_triangular 1 d.u 1 (z := x) (g := fun _ ↦ d.v) (differentiableAt_const _)

theorem fiber_faithful (k l : ℕ) :
    (∀ w : ℂ, d.c ^ k * w + l • d.v - w ∈ d.fiber) ↔ n ∣ k ∧ m ∣ l := by
  constructor
  · intro h
    let D : ℂ → d.fiber := fun w ↦ ⟨_, h w⟩
    have hd : Continuous D := by unfold D; fun_prop
    have he : D 1 = D 0 := (isPreconnected_range hd).subsingleton
      (Set.mem_range_self _) (Set.mem_range_self _)
    have h₁ : d.c ^ k + l • d.v - 1 = l • d.v := by
      simpa [D] using congrArg Subtype.val he
    have hp : d.c ^ k = 1 := by linear_combination h₁
    exact ⟨d.primitive.dvd_of_pow_eq_one k hp, (d.period l).mp (by simpa using h 0)⟩
  · rintro ⟨⟨i, rfl⟩, hm⟩ w
    rw [pow_mul, d.primitive.pow_eq_one, one_pow, one_mul, add_sub_cancel_left]
    exact (d.period l).mpr hm

end BiellipticData

end ComplexGeometry
