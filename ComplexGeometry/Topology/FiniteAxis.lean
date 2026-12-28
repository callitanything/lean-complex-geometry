module

public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Putting a finite set of points on an axis
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

/-- A shear followed by a vertical translation puts a finite set on the horizontal axis. -/
theorem exists_homeomorph_finite_axis {S : Set (ℝ × ℝ)} (h : S.Finite) :
    ∃ (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (A : Set ℝ), A.Finite ∧
      e '' S = A ×ˢ ({0} : Set ℝ) := by
  classical
  let B : Set ℝ := (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ (p.2.1 - p.1.1) / (p.1.2 - p.2.2)) '' (S ×ˢ S)
  have hB : B.Finite := (h.prod h).image _
  obtain ⟨t, ht⟩ := hB.exists_notMem
  let k : ℝ × ℝ → ℝ := fun p ↦ p.1 + t * p.2
  have hk : Set.InjOn k S := by
    intro p hp q hq he
    by_cases hy : p.2 = q.2
    · apply Prod.ext
      · change p.1 + t * p.2 = q.1 + t * q.2 at he
        rw [hy] at he
        linarith
      · exact hy
    · exfalso
      apply ht
      refine ⟨(p, q), ⟨hp, hq⟩, ?_⟩
      change (q.1 - p.1) / (p.2 - q.2) = t
      have hden : p.2 - q.2 ≠ 0 := sub_ne_zero.mpr hy
      apply (div_eq_iff hden).mpr
      change p.1 + t * p.2 = q.1 + t * q.2 at he
      linarith
  let A : Set ℝ := k '' S
  have hA : A.Finite := h.image k
  let : DiscreteTopology A := isDiscrete_iff_discreteTopology.mp hA.isDiscrete
  let pick (u : A) : ℝ × ℝ := Classical.choose u.property
  have hpick (u : A) : pick u ∈ S ∧ k (pick u) = u.val := Classical.choose_spec u.property
  let v : C(A, ℝ) := ⟨fun u ↦ (pick u).2, continuous_of_discreteTopology⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hA.isClosed v
  have hval (p : ℝ × ℝ) (hp : p ∈ S) : g (k p) = p.2 := by
    let u : A := ⟨k p, p, hp, rfl⟩
    have hpu : pick u = p := hk (hpick u).1 hp ((hpick u).2)
    have hh := congrArg (fun q : C(A, ℝ) ↦ q u) hg
    change g (k p) = (pick u).2 at hh
    rw [hpu] at hh
    exact hh
  let e₁ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := {
    toFun := fun p ↦ (p.1 + t * p.2, p.2)
    invFun := fun p ↦ (p.1 - t * p.2, p.2)
    left_inv := by intro p; ext <;> simp
    right_inv := by intro p; ext <;> simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let e₂ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := {
    toFun := fun p ↦ (p.1, p.2 - g p.1)
    invFun := fun p ↦ (p.1, p.2 + g p.1)
    left_inv := by intro p; ext <;> simp
    right_inv := by intro p; ext <;> simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  refine ⟨e₁.trans e₂, A, hA, ?_⟩
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    change k p ∈ A ∧ p.2 - g (k p) ∈ ({0} : Set ℝ)
    exact ⟨⟨p, hp, rfl⟩, by simp [hval p hp]⟩
  · rintro ⟨hqA, hq0⟩
    obtain ⟨p, hp, hpq⟩ := hqA
    refine ⟨p, hp, ?_⟩
    apply Prod.ext
    · exact hpq
    · change p.2 - g (k p) = q.2
      rw [hval p hp, sub_self]
      exact (Set.mem_singleton_iff.mp hq0).symm

end ComplexGeometry
