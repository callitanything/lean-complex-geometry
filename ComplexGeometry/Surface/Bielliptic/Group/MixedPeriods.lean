module

import ComplexGeometry.Surface.Bielliptic.Group.AxisLattice
import ComplexGeometry.Algebra.Lattice.Rotation.RotationSum
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# The extra translations in a rotation-invariant lattice

The two axes give a product sublattice. The remaining translations inject
into either elliptic curve. Rotation by an element of order six forces
this remaining group to vanish.
-/

@[expose] public noncomputable section

namespace ComplexGeometry

variable (L : Submodule ℤ (ℂ × ℂ))

/-- Periods on the horizontal complex line. -/
def axisPeriods : Submodule ℤ ℂ := L.comap (LinearMap.inl ℤ ℂ ℂ)

/-- The first coordinates of periods, modulo pure horizontal periods. -/
def mixedPeriods : AddSubgroup (ℂ ⧸ axisPeriods L) :=
  (L.map (LinearMap.fst ℤ ℂ ℂ)).toAddSubgroup.map (axisPeriods L).mkQ.toAddMonoidHom

theorem mem_axisPeriods {u : ℂ} : u ∈ axisPeriods L ↔ (u, (0 : ℂ)) ∈ L := Iff.rfl

theorem mem_mixedPeriods {u : ℂ} :
    (axisPeriods L).mkQ u ∈ mixedPeriods L ↔ ∃ v : ℂ, (u, v) ∈ L := by
  constructor
  · rintro ⟨w, ⟨x, hx, rfl⟩, h⟩
    change (axisPeriods L).mkQ x.1 = (axisPeriods L).mkQ u at h
    have hu : (x.1 - u, (0 : ℂ)) ∈ L := (mem_axisPeriods L).mp
      ((Submodule.Quotient.mk_eq_zero _).mp (by
        change (axisPeriods L).mkQ (x.1 - u) = 0
        rw [map_sub, h, sub_self]))
    exact ⟨x.2, by
      have he : x - (x.1 - u, (0 : ℂ)) = (u, x.2) := by ext <;> simp
      exact he ▸ L.sub_mem hx hu⟩
  · rintro ⟨v, hv⟩
    exact ⟨u, ⟨(u, v), hv, rfl⟩, rfl⟩

instance discrete_axisPeriods [DiscreteTopology L] : DiscreteTopology (axisPeriods L) :=
  discrete_first_periods L _ (by decide : 0 < 1) fun z hz ↦
    by simpa only [one_smul] using (mem_axisPeriods L).mp hz

theorem full_axisPeriods [DiscreteTopology L] [IsZLattice ℝ L] {n : ℕ}
    (hn : 0 < n) (h : ∀ x ∈ L, (n • x.1, (0 : ℂ)) ∈ L) :
    IsZLattice ℝ (axisPeriods L) := by
  let C := Submodule.span ℝ (axisPeriods L : Set ℂ)
  have hs : Submodule.span ℝ (L : Set (ℂ × ℂ)) ≤ C.comap (LinearMap.fst ℝ ℂ ℂ) := by
    apply Submodule.span_le.mpr
    intro x hx
    have ht : (n : ℝ) • x.1 ∈ C := by
      rw [Nat.cast_smul_eq_nsmul]
      exact Submodule.subset_span ((mem_axisPeriods L).mpr (h x hx))
    have hn' : (n : ℝ) ≠ 0 := by positivity
    change x.1 ∈ C
    simpa only [smul_smul, inv_mul_cancel₀ hn', one_smul] using C.smul_mem (n : ℝ)⁻¹ ht
  rw [IsZLattice.span_top (K := ℝ) (L := L)] at hs
  exact ⟨top_unique fun z _ ↦ hs (show (z, (0 : ℂ)) ∈ ⊤ from trivial)⟩

variable {n : ℕ} {c : ℂ} (hc : IsPrimitiveRoot c n)
    (h : ∀ x ∈ L, (x.1, c * x.2) ∈ L)

include hc h in
theorem axis_multiple_of_dvd {a b : ℕ} (hn : n = a * b) (ha : 1 < a) (hb : 0 < b)
    (x : ℂ × ℂ) (hx : x ∈ L) : a • x.1 ∈ axisPeriods L := by
  have he : c ^ b ≠ 1 := by
    intro he
    have hd := hc.dvd_of_pow_eq_one b he
    have hl : b < n := by rw [hn]; nlinarith
    exact (not_le.mpr hl) (Nat.le_of_dvd hb hd)
  have hp : (c ^ b) ^ a = 1 := by rw [← pow_mul, mul_comm, ← hn, hc.pow_eq_one]
  refine horizontal_multiple_mem_of_rotation L he hp ?_ x hx
  intro y hy
  have hall (k : ℕ) : (y.1, c ^ k * y.2) ∈ L := by
    induction k with
    | zero => simpa using hy
    | succ k ih => simpa only [pow_succ', mul_assoc] using h _ ih
  exact hall b

include hc h in
theorem axis_mem_of_six (hn : n = 6) (x : ℂ × ℂ) (hx : x ∈ L) : x.1 ∈ axisPeriods L := by
  have h₂ := axis_multiple_of_dvd L hc h (a := 2) (b := 3) hn (by decide) (by decide) x hx
  have h₃ := axis_multiple_of_dvd L hc h (a := 3) (b := 2) hn (by decide) (by decide) x hx
  rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul] at h₃
  simpa using (axisPeriods L).sub_mem h₃ h₂

end ComplexGeometry
