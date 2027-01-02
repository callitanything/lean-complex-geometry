module

import ComplexGeometry.Algebra.GroupExtension.Cyclic.CyclicRelations
public import ComplexGeometry.Surface.Bielliptic.Group.AxisLattice
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The orbits of a cyclic affine action in diagonal coordinates

A nonidentity power with a trivial displacement on the first coordinate
modulo the projected lattice would have a fixed point on the torus.
This determines the fiber relation on every vertical line.
-/

public section

open Function

namespace ComplexGeometry.DiagonalAction

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {n : ℕ} [NeZero n] [MulAction (rootsOfUnity n ℂ) X]
  {π : ℂ × ℂ → X} {q : X → Y} {L : Submodule ℤ (ℂ × ℂ)}
  {ζ : rootsOfUnity n ℂ} {b : ℂ}
  (hπ : ∀ x y, π x = π y ↔ x - y ∈ L)
  (ha : ∀ z w, π (z + b, (ζ.val : ℂ) * w) = ζ • π (z, w))
  (hζ : IsPrimitiveRoot (ζ.val : ℂ) n)
  (hq : IsQuotientCoveringMap q (rootsOfUnity n ℂ))

omit [TopologicalSpace X] [NeZero n] in
include ha in
theorem iterate (k : ℕ) (z w : ℂ) :
    π (z + k • b, (ζ.val : ℂ) ^ k * w) = ζ ^ k • π (z, w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ← add_assoc, pow_succ', mul_assoc, ha, ih, pow_succ', mul_smul]

omit [TopologicalSpace X] [NeZero n] in
include hπ ha in
theorem rotation_preserves (x : ℂ × ℂ) (hx : x ∈ L) :
    (x.1, (ζ.val : ℂ) * x.2) ∈ L := by
  have he : π (x.1, x.2) = π (0, 0) := (hπ _ _).mpr (by change x - 0 ∈ L; simpa using hx)
  have h := (hπ (x.1 + b, (ζ.val : ℂ) * x.2) (0 + b, (ζ.val : ℂ) * 0)).mp
    (by rw [ha, ha, he])
  simpa [Prod.mk_sub_mk] using h

omit [TopologicalSpace X] [NeZero n] in
include hπ ha in
theorem multiple_mem : (n • b, (0 : ℂ)) ∈ L := by
  have hone : ζ ^ n = 1 := Subtype.ext (Units.ext ((mem_rootsOfUnity' _ _).mp ζ.property))
  have he := iterate ha n 0 0
  rw [hone, one_smul] at he
  simpa using (hπ _ _).mp he

include hπ ha hζ hq in
theorem eq_iff (x y : ℂ × ℂ) :
    (q ∘ π) x = (q ∘ π) y ↔
      ∃ k : ℕ, k < n ∧ x - (y.1 + k • b, (ζ.val : ℂ) ^ k * y.2) ∈ L := by
  simp only [Function.comp_apply]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (hq.apply_eq_iff_mem_orbit.mp h)
    obtain ⟨k, hk, rfl⟩ := exists_pow_eq_rootsOfUnity hζ g
    exact ⟨k, hk, (hπ _ _).mp (by rw [iterate ha]; exact hg.symm)⟩
  · rintro ⟨k, _, hk⟩
    rw [(hπ _ _).mpr hk, iterate ha, hq.map_smul]

omit [NeZero n] in
include hπ ha hq in
theorem pow_eq_one_of_projected_period {k : ℕ} {u : ℂ} (hu : (-(k • b), u) ∈ L) :
    (ζ.val : ℂ) ^ k = 1 := by
  by_contra hne
  let m := u / (1 - (ζ.val : ℂ) ^ k)
  have hm : (1 - (ζ.val : ℂ) ^ k) * m = u :=
    mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hne))
  have he : π (0, m) = π (0 + k • b, (ζ.val : ℂ) ^ k * m) := by
    apply (hπ _ _).mpr
    rw [sub_mul, one_mul] at hm
    rw [Prod.mk_sub_mk, zero_add, zero_sub, hm]
    exact hu
  rw [iterate ha] at he
  have hg : ζ ^ k = 1 := hq.isCancelSMul.right_cancel' _ _ (π (0, m))
    (he.symm.trans (one_smul _ _).symm)
  exact hne (congrArg (fun g : rootsOfUnity n ℂ ↦ (g.val : ℂ)) hg)

include hπ ha hζ hq in
theorem vertical_eq_iff (z w t : ℂ) :
    (q ∘ π) (z, w) = (q ∘ π) (z, t) ↔ w - t ∈ verticalPeriods L := by
  constructor
  · intro h
    obtain ⟨k, hk, hL⟩ := (eq_iff hπ ha hζ hq _ _).mp h
    simp only [Prod.mk_sub_mk, sub_add_eq_sub_sub, sub_self, zero_sub] at hL
    have hp := pow_eq_one_of_projected_period hπ ha hq hL
    have hd := hζ.dvd_of_pow_eq_one k hp
    have hz : k = 0 := Nat.eq_zero_of_dvd_of_lt hd hk
    subst k
    change ((0 : ℂ), w - t) ∈ L
    simpa using hL
  · intro h
    apply congrArg q
    apply (hπ _ _).mpr
    rw [Prod.mk_sub_mk, sub_self]
    exact h

end ComplexGeometry.DiagonalAction
