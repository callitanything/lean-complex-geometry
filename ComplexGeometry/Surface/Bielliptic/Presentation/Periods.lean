module

import ComplexGeometry.Surface.Bielliptic.Group.AxisDecomposition
import ComplexGeometry.Surface.EllipticBundle.Diagonal.DiagonalAction
public import ComplexGeometry.Surface.Bielliptic.Group.Data
public import ComplexGeometry.Surface.Bielliptic.Group.Type
public import Mathlib.Topology.Covering.Quotient
import ComplexGeometry.Algebra.GroupExtension.Cyclic.CyclicRelations

/-!
# The product presentation of a diagonal torus quotient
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

include hπ ha hζ hq in
theorem exists_bielliptic_data [DiscreteTopology L] [IsZLattice ℝ L]
    (hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6) :
    ∃ (m : ℕ) (d : BiellipticData n m), BiellipticType n m ∧
      d.c = (ζ.val : ℂ) ∧ d.b = b ∧
      (∀ x y, π x = π y ↔ ∃ l : ℕ, d.shift^[l] x - y ∈ d.lattice) ∧
      ∀ x y, (q ∘ π) x = (q ∘ π) y ↔ d.Related x y := by
  have hb : n • b ∈ axisPeriods L := multiple_mem hπ ha
  have hf (k : ℕ) (hk : (axisPeriods L).mkQ (k • b) ∈ mixedPeriods L) : n ∣ k := by
    obtain ⟨v, hv⟩ := (mem_mixedPeriods L).mp hk
    exact hζ.dvd_of_pow_eq_one k (pow_eq_one_of_projected_period hπ ha hq (u := -v)
      (by simpa [Prod.neg_mk] using L.neg_mem hv))
  obtain ⟨m, d, ht, hc, hd, he⟩ := exists_bielliptic_lattice L hζ
    (rotation_preserves hπ ha) hb hf hn
  have he' (x y : ℂ × ℂ) : π x = π y ↔ ∃ l : ℕ, d.shift^[l] x - y ∈ d.lattice := by
    rw [eq_comm, hπ, he]
    apply exists_congr
    intro l
    have hh : y - x - (l • d.u, l • d.v) = -(d.shift^[l] x - y) := by
      rw [d.shift_iterate]
      ext <;> simp <;> ring
    rw [hh, Submodule.neg_mem_iff]
  have hj (x : ℂ × ℂ) (k : ℕ) : π (d.rotate^[k] x) = ζ ^ k • π x := by
    rw [d.rotate_iterate, hc, hd, iterate ha]
  refine ⟨m, d, ht, hc, hd, he', fun x y ↦ ?_⟩
  simp only [comp_apply, BiellipticData.Related, d.transform_eq]
  constructor
  · intro hy
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (hq.apply_eq_iff_mem_orbit.mp hy.symm)
    obtain ⟨k, _, rfl⟩ := exists_pow_eq_rootsOfUnity hζ g
    exact ⟨k, (he' _ _).mp ((hj x k).trans hg)⟩
  · rintro ⟨k, heq⟩
    have hy := (he' _ _).mpr heq
    rw [← hy, hj, hq.map_smul]

end ComplexGeometry.DiagonalAction
