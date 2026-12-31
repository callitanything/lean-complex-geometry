module

public import ComplexGeometry.Surface.Inoue.Group.Conjugation
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Integral relations among the periods of a shear surface

The offsets in the conjugates of the two noncentral generators enter
the same relations as the rows of the matrix minus the identity.
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.InoueNMatrix

open ShearLattice

variable (d : InoueNMatrix)

abbrev Coordinates := (Fin 2 → ℤ) × ℤ

def relations : Submodule ℤ Coordinates :=
  Submodule.span ℤ (insert (0, d.r) (insert (0, d.N.det - 1)
    (range fun i ↦ (d.N i - axis i 1, d.p i))))

abbrev Coinvariants := Coordinates ⧸ d.relations

def q : Coordinates →ₗ[ℤ] d.Coinvariants := d.relations.mkQ

theorem q_zero (x : Coordinates) : d.q x = 0 ↔ x ∈ d.relations :=
  Submodule.Quotient.mk_eq_zero _

theorem q_twist (k : ℤ) : d.q (0, d.r * k) = 0 := by
  rw [d.q_zero, show ((0, d.r * k) : Coordinates) = k • (0, d.r) by simp [mul_comm]]
  exact d.relations.smul_mem _ (Submodule.subset_span (Or.inl rfl))

theorem q_sign : d.q (0, d.N.det) = d.q (0, 1) := by
  rw [← sub_eq_zero, ← map_sub, d.q_zero]
  apply Submodule.subset_span
  exact Or.inr (Or.inl (by simp))

theorem q_row (i : Fin 2) : d.q (d.N i, d.p i) = d.q (axis i 1, 0) := by
  rw [← sub_eq_zero, ← map_sub, d.q_zero]
  apply Submodule.subset_span
  exact Or.inr (Or.inr ⟨i, by simp⟩)

def periodMap : d.lattice.group →* Multiplicative d.Coinvariants where
  toFun g := .ofAdd (d.q (d.lattice.index g, d.lattice.central g))
  map_one' := by
    rw [← d.lattice.period_one, d.lattice.index_period, d.lattice.central_period]
    exact congrArg Multiplicative.ofAdd (map_zero d.q)
  map_mul' g h := by
    obtain ⟨l, k, rfl⟩ := d.lattice.exists_period g
    obtain ⟨m, j, rfl⟩ := d.lattice.exists_period h
    rw [d.lattice.mul_period]
    apply Multiplicative.ext
    simp only [d.lattice.index_period, d.lattice.central_period, toAdd_mul]
    have he : ((l + m, k + j - d.lattice.r * l 1 * m 0) : Coordinates) =
        (l, k) + (m, j) - (0, d.r * (l 1 * m 0)) := by simp [lattice, mul_assoc]
    rw [he, map_sub, d.q_twist, sub_zero, map_add]
    rfl

theorem periodMap_apply (l : Fin 2 → ℤ) (k : ℤ) :
    d.periodMap (d.lattice.period l k) = .ofAdd (d.q (l, k)) := by
  simp [periodMap]

theorem periodMap_surjective : Surjective d.periodMap := by
  intro x
  obtain ⟨⟨l, k⟩, h⟩ := d.relations.mkQ_surjective x.toAdd
  exact ⟨_, (d.periodMap_apply l k).trans (congrArg Multiplicative.ofAdd h)⟩

theorem periodMap_transform (l : Fin 2 → ℤ) (k : ℤ) :
    d.periodMap (d.transform l k) = d.periodMap (d.lattice.period l k) := by
  have hc : d.periodMap (d.lattice.center ^ d.N.det) = d.periodMap d.lattice.center := by
    rw [d.lattice.center_zpow, d.periodMap_apply, d.q_sign]
    exact (d.periodMap_apply _ _).symm
  have hg (i : Fin 2) : d.periodMap (d.lattice.period (d.N i) (d.p i)) =
      d.periodMap (d.lattice.generator i) := by
    rw [d.periodMap_apply, d.q_row]
    exact (d.periodMap_apply _ _).symm
  rw [d.lattice.normal_form l k, transform, map_mul, map_zpow, hc, map_mul, map_zpow, map_zpow,
    hg, hg, map_mul, map_mul, map_zpow, map_zpow, map_zpow]

end ComplexGeometry.InoueNMatrix
