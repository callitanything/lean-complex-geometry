module

import ComplexGeometry.Topology.Homology.DegreeOne.HomologyStructure
import Mathlib.LinearAlgebra.Dimension.Constructions
public import ComplexGeometry.Topology.Betti.Basic
public import ComplexGeometry.Topology.Homology.Singular.SingularMap
import ComplexGeometry.Algebra.Character.ExtendedRank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.ContinuousFunctionalCalculus

/-!
# A homology character nonzero on a fiber contributes to the first Betti number
-/

public section

open Function Module

namespace ComplexGeometry

universe u

variable {X B : Type u} [TopologicalSpace X] [TopologicalSpace B]

theorem FirstHomology.map_const (b : B) (a : FirstHomology X) :
    FirstHomology.map (ContinuousMap.const X b) a = 0 := by
  let f : C(X, PUnit.{u+1}) := ContinuousMap.const X PUnit.unit
  let g : C(PUnit.{u+1}, B) := ContinuousMap.const _ b
  have := subsingleton_firstHomology_of_simplyConnected PUnit.{u+1}
  change FirstHomology.map (g.comp f) a = 0
  rw [FirstHomology.map_comp, Subsingleton.elim (FirstHomology.map f a) 0, map_zero]

theorem FirstHomology.map_fiber (p : C(X,B)) {b : B} (a : FirstHomology (p ⁻¹' {b})) :
    FirstHomology.map p (FirstHomology.map
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(p ⁻¹' {b}, X)) a) = 0 := by
  let i : C(p ⁻¹' {b}, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  have he : p.comp i = ContinuousMap.const _ b := ContinuousMap.ext fun x ↦ x.property
  rw [← FirstHomology.map_comp, he, FirstHomology.map_const]

theorem firstBettiNumber_eq_rank_homology_characters (X : Type u) [TopologicalSpace X] :
    firstBettiNumber X = Cardinal.toENat (Module.rank ℝ (FirstHomology X →+ ℝ)) := by
  have h (A : Type u) [AddCommGroup A] [m : Module ℤ A] :
      Cardinal.toENat (Module.rank ℤ A) = Cardinal.toENat (Module.rank ℝ (A →+ ℝ)) := by
    cases Subsingleton.elim (AddCommGroup.toIntModule A) m
    exact (toENat_rank_real_characters_eq_int A).symm
  exact h (FirstHomology X)

/-- A nonzero value on the kernel gives a direction independent of all
characters pulled back from the base. No finite generation is needed. -/
theorem firstBettiNumber_add_one_le_of_character {p : C(X,B)}
    (hs : Surjective (FirstHomology.map p)) {L : FirstHomology X →+ ℝ}
    {a : FirstHomology X} (ha : FirstHomology.map p a = 0) (hn : L a ≠ 0) :
    firstBettiNumber B + 1 ≤ firstBettiNumber X := by
  let j : ((FirstHomology B →+ ℝ) × ℝ) →ₗ[ℝ] (FirstHomology X →+ ℝ) :=
    { toFun v := v.1.comp (FirstHomology.map p) + v.2 • L
      map_add' u v := by ext; simp; ring
      map_smul' c v := by ext; simp; ring }
  have hj : Injective j := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨f,t⟩ he
    have h (z) : f (FirstHomology.map p z) + t * L z = 0 := DFunLike.congr_fun he z
    have ht : t = 0 := by simpa [ha, hn] using h a
    refine Prod.ext ?_ ht
    apply AddMonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := hs y
    simpa [ht] using h x
  rw [firstBettiNumber_eq_rank_homology_characters B,
    firstBettiNumber_eq_rank_homology_characters X]
  have h : Cardinal.toENat (Module.rank ℝ ((FirstHomology B →+ ℝ) × ℝ)) ≤
      Cardinal.toENat (Module.rank ℝ (FirstHomology X →+ ℝ)) :=
    Cardinal.toENat.monotone (LinearMap.rank_le_of_injective j hj)
  simpa only [rank_prod, rank_self, map_add, Cardinal.toENat_lift, map_one] using h

end ComplexGeometry
