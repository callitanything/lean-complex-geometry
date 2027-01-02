module

import ComplexGeometry.Surface.Blowup.Numerical.Cycle
import ComplexGeometry.Surface.Intersection.Cycle.CycleFiber
public import ComplexGeometry.Surface.Blowup.Transform.StrictTransform
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Intersection multiplicities at the center and at infinitely near points
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Module
open scoped RiemannSphere

namespace PointBlowup

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections} (ha : L.multiplicityAt s a ≠ ⊤)
  (hb : K.multiplicityAt t a ≠ ⊤)
  [CompactSpace X] (hs : Dense {x | s.val x ≠ 0}) (hf : (commonZeros s t).Finite)

include hs hf

/-- Strict transform against total transform preserves the whole local length. -/
theorem localIntersection_eq_sum_strict_total :
    (localIntersection s t a : ℤ) =
      ∑ᶠ p ∈ blowdown e a ⁻¹' {a},
        (localIntersection (strictTransform e a s ha) (totalTransform e a t) p : ℤ) := by
  have he := DFunLike.congr_fun (mapDomain_intersectionCycle_strict_total e a ha hs hf) a
  rw [mapDomain_eq_sum_fiber,intersectionCycle_apply] at he
  exact he.symm

/-- The two strict transforms account for the excess over the product of multiplicities. -/
theorem localIntersection_eq_mul_add_sum :
    (localIntersection s t a : ℤ) =
      (L.multiplicityAt s a).toNat * ((K.multiplicityAt t a).toNat : ℤ) +
      ∑ᶠ p ∈ blowdown e a ⁻¹' {a},
        (localIntersection (strictTransform e a s ha) (strictTransform e a t hb) p : ℤ) := by
  have he := DFunLike.congr_fun (intersectionCycle_strict_strict e a ha hb hs hf) a
  rw [add_apply,Finsupp.single_eq_same,mapDomain_eq_sum_fiber,intersectionCycle_apply,add_comm] at he
  exact he

include e ha hb in
theorem mul_le_localIntersection :
    (L.multiplicityAt s a).toNat * (K.multiplicityAt t a).toNat ≤ localIntersection s t a := by
  have he := DFunLike.congr_fun (intersectionCycle_strict_strict e a ha hb hs hf) a
  rw [add_apply,Finsupp.single_eq_same,intersectionCycle_apply] at he
  have hn := mapDomain_nonneg (blowdown e a) _
    a (intersectionCycle_nonneg (finite_commonZeros_strict_strict e a ha hb hf))
  exact_mod_cast (he.symm ▸ le_add_of_nonneg_left hn :
    ((L.multiplicityAt s a).toNat : ℤ) * (K.multiplicityAt t a).toNat ≤ (localIntersection s t a : ℤ))

theorem localIntersection_eq_mul_iff :
    localIntersection s t a = (L.multiplicityAt s a).toNat * (K.multiplicityAt t a).toNat ↔
      ∀ b : RiemannSphere, (strictTransform e a s ha).val (exceptional e a b) = 0 →
        (strictTransform e a t hb).val (exceptional e a b) ≠ 0 := by
  let D := intersectionCycle (finite_commonZeros_strict_strict e a ha hb hf)
  have he := DFunLike.congr_fun (intersectionCycle_strict_strict e a ha hb hs hf) a
  rw [add_apply,Finsupp.single_eq_same,intersectionCycle_apply] at he
  have hd : localIntersection s t a = (L.multiplicityAt s a).toNat * (K.multiplicityAt t a).toNat ↔
      D.mapDomain (blowdown e a) a = 0 := by
    rw [← Nat.cast_inj (R := ℤ),he,Nat.cast_mul,add_eq_right]
  rw [hd,mapDomain_intersectionCycle_eq_zero_iff]
  constructor
  · intro h b h₁ h₂
    exact h (exceptional e a b) rfl ⟨h₁,h₂⟩
  · intro h p hp hz
    obtain ⟨b,rfl⟩ := (show p ∈ range (exceptional e a) from by rw [range_exceptional]; exact hp)
    exact h b hz.1 hz.2

end PointBlowup

end ComplexGeometry
