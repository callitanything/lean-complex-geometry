module

public import Mathlib.Data.Finsupp.Weight
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
import ComplexGeometry.Surface.Intersection.Local.IsolatedLength

/-!
# The zero-cycle of two sections with finitely many common zeros
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

/-- A zero-cycle is determined by its degree and all but one coefficient. -/
theorem cycle_eq_of_degree {X : Type*} (a : X) {D F : X →₀ ℤ}
    (hd : D.degree = F.degree) (h : ∀ x, x ≠ a → D x = F x) : D = F := by
  classical
  have hh : (D-F).support ⊆ {a} := by
    intro x hx
    by_contra ne
    exact (Finsupp.mem_support_iff.mp hx)
      (sub_eq_zero.mpr (h x (fun he ↦ ne (Finset.mem_singleton.mpr he))))
  obtain ⟨c,hc⟩ := Finsupp.support_subset_singleton'.mp hh
  have hz : (D-F).degree = 0 := by rw [map_sub,hd,sub_self]
  rw [hc,Finsupp.degree_single] at hz
  exact sub_eq_zero.mp (by simpa [hz] using hc)

/-- At a singleton fiber, pushforward keeps the coefficient. -/
theorem mapDomain_apply_unique {X Y : Type*} (p : Y → X) (D : Y →₀ ℤ)
    (x : X) (y : Y) (he : p y = x) (hu : ∀ z, p z = x → z = y) :
    D.mapDomain p x = D y := by
  classical
  rw [Finsupp.mapDomain_apply,Finsupp.sum_eq_single y,he,Finsupp.single_eq_same]
  · intro z _ hz
    exact Finsupp.single_eq_of_ne (fun h ↦ hz (hu z h.symm))
  · intro
    simp

namespace LineCocycle

variable {E ι κ : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections} (hf : (commonZeros s t).Finite)

/-- The local lengths as a zero-cycle on the ambient manifold. -/
def intersectionCycle : X →₀ ℤ :=
  Finsupp.ofSupportFinite (fun x ↦ (localIntersection s t x : ℤ)) (by
    apply hf.subset
    intro x hx
    by_contra he
    exact hx (by simp [localIntersection_eq_zero s t x he]))

@[simp] theorem intersectionCycle_apply (x : X) :
    intersectionCycle hf x = localIntersection s t x := rfl

theorem intersectionCycle_nonneg (x : X) : 0 ≤ intersectionCycle hf x :=
  Int.natCast_nonneg _

theorem degree_intersectionCycle :
    (intersectionCycle hf).degree = ∑ᶠ x : X, (localIntersection s t x : ℤ) := by
  symm
  apply finsum_eq_sum_of_support_subset
  intro x hx
  exact Finsupp.mem_support_iff.mpr hx

theorem support_intersectionCycle [T1Space X] [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ,E) ∞ X] :
    (intersectionCycle hf).support = hf.toFinset := by
  ext x
  rw [Finsupp.mem_support_iff,intersectionCycle_apply,Int.natCast_ne_zero,
    ← Nat.pos_iff_ne_zero, (isolatedCommonZeroAt_of_finite x hf).pos_iff,hf.mem_toFinset]
  rfl

end LineCocycle

end ComplexGeometry
