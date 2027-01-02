module

import ComplexGeometry.Sheaf.Period.Integral.IntegralValueLift
public import ComplexGeometry.Manifold.Function.Basic
public import ComplexGeometry.Sheaf.Period.Integral.IntegralFirstSections

/-!
# Evaluation of compatible holomorphic functions depends only on the fiber class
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

theorem periodValue_eq_of_integralFirstValue_eq
    (e : V ≤ U) (i : W ≤ U) (b : B) (hv : b ∈ V) (hw : b ∈ W)
    (s : integralFirstSections p V) (t : integralFirstSections p W)
    (he : integralFirstValue p hp b hv s = integralFirstValue p hp b hw t) :
    φ e s ⟨b, hv⟩ = φ i t ⟨b, hw⟩ := by
  let K : Opens B := V ⊓ W
  have hb : b ∈ K := ⟨hv, hw⟩
  let s' := integralFirstRestrict p (inf_le_left : K ≤ V) s
  let t' := integralFirstRestrict p (inf_le_right : K ≤ W) t
  have he' : integralFirstValue p hp b hb s' = integralFirstValue p hp b hb t' := by
    dsimp only [s', t']
    rw [integralFirstValue_restrict, integralFirstValue_restrict]
    exact he
  obtain ⟨T, j, hbT, hj⟩ := (integralFirstValue_eq_iff p hp b hb s' t').mp he'
  have hst : integralFirstRestrict p (j.trans inf_le_left) s =
      integralFirstRestrict p (j.trans inf_le_right) t := by
    simpa only [s', t', integralFirstRestrict, res_res] using hj
  calc
    φ e s ⟨b, hv⟩ = φ ((j.trans inf_le_left).trans e)
        (integralFirstRestrict p (j.trans inf_le_left) s) ⟨b, hbT⟩ := by
      rw [hφ]
      rfl
    _ = φ ((j.trans inf_le_right).trans i)
        (integralFirstRestrict p (j.trans inf_le_right) t) ⟨b, hbT⟩ := by rw [hst]
    _ = φ i t ⟨b, hw⟩ := by
      rw [hφ]
      rfl

end ComplexGeometry
