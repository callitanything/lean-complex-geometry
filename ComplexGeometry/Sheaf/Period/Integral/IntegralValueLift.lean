module

public import ComplexGeometry.Sheaf.Period.Integral.IntegralFirstSections
import ComplexGeometry.Sheaf.Fiber.DirectImage.FiberGermLift

/-!
# Representatives of integral classes over a neighborhood of a given fiber
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

open DirectImage

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X]
  (p : C(X, B)) (hp : IsProperMap p) {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

include hp in
theorem exists_integralFirstValue (b : U) (x : fiberCohomology p b.val ℤ) :
    ∃ (V : Opens B) (_ : V ≤ U) (hb : b.val ∈ V) (t : integralFirstSections p V),
      integralFirstValue p hp b.val hb t = x := by
  let J := injectiveResolution (GX (TopCat.of X) ℤ)
  obtain ⟨W, hbW, z, hz⟩ := exists_constantCycle p J hp b.val x
  let t : integralFirstSections p W := project p J W z
  have ht : integralFirstValue p hp b.val hbW t = x := by
    rw [show integralFirstValue p hp b.val hbW t = constantValue p J hp b.val hbW (project p J W z) from rfl,
      constantValue_project, hz]
  have hbUW : b.val ∈ U ⊓ W := ⟨b.property, hbW⟩
  refine ⟨U ⊓ W, inf_le_left, hbUW, integralFirstRestrict p inf_le_right t, ?_⟩
  exact (integralFirstValue_restrict p hp inf_le_right b.val hbUW t).trans ht

theorem integralFirstValue_eq_iff (b : B) (hb : b ∈ U) (s t : integralFirstSections p U) :
    integralFirstValue p hp b hb s = integralFirstValue p hp b hb t ↔
      ∃ (V : Opens B) (e : V ≤ U), b ∈ V ∧
        integralFirstRestrict p e s = integralFirstRestrict p e t := by
  constructor
  · intro h
    have hz : integralFirstValue p hp b hb (s - t) = 0 := by simp [h]
    obtain ⟨V, e, hbV, hV⟩ := (integralFirstValue_eq_zero_iff p hp b hb (s - t)).mp hz
    refine ⟨V, e, hbV, ?_⟩
    exact sub_eq_zero.mp (by simpa only [map_sub] using hV)
  · rintro ⟨V, e, hbV, hV⟩
    have hv := congrArg (integralFirstValue p hp b hbV) hV
    simpa only [integralFirstValue_restrict] using hv

end ComplexGeometry
