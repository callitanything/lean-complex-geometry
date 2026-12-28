module

public import ComplexGeometry.Sheaf.Period.Gluing.PeriodValueLift
public import ComplexGeometry.Sheaf.Period.Gluing.IntegralPeriods

/-!
# From compatible maps of integral sections to holomorphic periods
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

theorem exists_integralPeriods_of_sections :
    ∃ P : IntegralPeriods p hp U, ∀ {V : Opens B} (e : V ≤ U) (t : integralFirstSections p V),
      P.period e t = φ e t := by
  classical
  let value : ∀ b : U, fibreCohomology p b.val ℤ →+ ℂ :=
    fun b ↦ Classical.choose (existsUnique_periodValue (hp := hp) φ hφ b)
  have hv {V : Opens B} (b : U) (e : V ≤ U) (hb : b.val ∈ V) (t : integralFirstSections p V) :
      value b (integralFirstValue p hp b.val hb t) = φ e t ⟨b.val, hb⟩ :=
    (Classical.choose_spec (existsUnique_periodValue (hp := hp) φ hφ b)).1 V e hb t
  let P : IntegralPeriods p hp U := {
    value := value
    holomorphic := by
      intro V e t
      have heq : (fun b : V ↦ value ⟨b.val, e b.property⟩
          (integralFirstValue p hp b.val b.property t)) = φ e t := by
        funext b
        exact hv ⟨b.val, e b.property⟩ e b.property t
      rw [heq]
      exact (φ e t).contMDiff }
  refine ⟨P, ?_⟩
  intro V e t
  ext b
  exact hv ⟨b.val, e b.property⟩ e b.property t

end ComplexGeometry
