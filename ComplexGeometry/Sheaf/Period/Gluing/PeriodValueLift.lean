module

import ComplexGeometry.Sheaf.Period.Gluing.PeriodValueCongr
public import ComplexGeometry.Manifold.Function.Basic
public import ComplexGeometry.Sheaf.Period.Integral.IntegralFirstSections
import ComplexGeometry.Sheaf.Period.Integral.IntegralValueLift

/-!
# An additive period map on each fiber, including singular fibers
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X] [ChartedSpace ℂ B]
  {p : C(X, B)} {hp : IsProperMap p} {U V W : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

variable (φ : ∀ {V : Opens B}, V ≤ U → integralFirstSections p V →+ HolomorphicFunction ℂ V)
  (hφ : ∀ {V W : Opens B} (e : V ≤ U) (i : W ≤ V) (t : integralFirstSections p V),
    φ (i.trans e) (integralFirstRestrict p i t) = holomorphicRestrict i (φ e t))

include hφ

include hp in
theorem existsUnique_periodValue (b : U) :
    ∃! f : fiberCohomology p b.val ℤ →+ ℂ,
      ∀ (V : Opens B) (e : V ≤ U) (hb : b.val ∈ V) (t : integralFirstSections p V),
        f (integralFirstValue p hp b.val hb t) = φ e t ⟨b.val, hb⟩ := by
  classical
  have hex : ∀ x : fiberCohomology p b.val ℤ, ∃ z : ℂ,
      ∀ (V : Opens B) (e : V ≤ U) (hb : b.val ∈ V) (t : integralFirstSections p V),
        integralFirstValue p hp b.val hb t = x → φ e t ⟨b.val, hb⟩ = z := by
    intro x
    obtain ⟨V, e, hb, t, ht⟩ := exists_integralFirstValue p hp b x
    refine ⟨φ e t ⟨b.val, hb⟩, ?_⟩
    intro W i hw s hs
    exact periodValue_eq_of_integralFirstValue_eq φ hφ i e b.val hw hb s t (hs.trans ht.symm)
  let f : fiberCohomology p b.val ℤ → ℂ := fun x ↦ Classical.choose (hex x)
  have hf : ∀ (V : Opens B) (e : V ≤ U) (hb : b.val ∈ V) (t : integralFirstSections p V),
      f (integralFirstValue p hp b.val hb t) = φ e t ⟨b.val, hb⟩ := by
    intro V e hb t
    exact (Classical.choose_spec (hex _) V e hb t rfl).symm
  have fzero : f 0 = 0 := by
    have hz := hf U le_rfl b.property 0
    simpa using hz
  have fadd : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    obtain ⟨V, e, hv, s, hs⟩ := exists_integralFirstValue p hp b x
    obtain ⟨W, i, hw, t, ht⟩ := exists_integralFirstValue p hp b y
    let K := V ⊓ W
    have hk : b.val ∈ K := ⟨hv, hw⟩
    let s' := integralFirstRestrict p (inf_le_left : K ≤ V) s
    let t' := integralFirstRestrict p (inf_le_right : K ≤ W) t
    have hs' : integralFirstValue p hp b.val hk s' = x := by
      dsimp only [s']; rw [integralFirstValue_restrict, hs]
    have ht' : integralFirstValue p hp b.val hk t' = y := by
      dsimp only [t']; rw [integralFirstValue_restrict, ht]
    have hab := hf K (inf_le_left.trans e) hk (s' + t')
    have has := hf K (inf_le_left.trans e) hk s'
    have hat := hf K (inf_le_left.trans e) hk t'
    rw [map_add, hs', ht'] at hab
    rw [map_add] at hab
    change f (x + y) = ((φ (inf_le_left.trans e)) s') ⟨b.val, hk⟩ + ((φ (inf_le_left.trans e)) t') ⟨b.val, hk⟩ at hab
    rw [← has, ← hat, hs', ht'] at hab
    exact hab
  let F : fiberCohomology p b.val ℤ →+ ℂ := { toFun := f, map_zero' := fzero, map_add' := fadd }
  refine ⟨F, ?_, ?_⟩
  · exact hf
  · intro G hG
    ext x
    obtain ⟨V, e, hb, t, ht⟩ := exists_integralFirstValue p hp b x
    change G x = f x
    rw [← ht]
    exact (hG V e hb t).trans (hf V e hb t).symm

end ComplexGeometry
