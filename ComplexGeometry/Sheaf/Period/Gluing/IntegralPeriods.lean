module

public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Manifold.Function.Basic

/-!
# Holomorphic periods of the first integral direct image
-/

@[expose] public noncomputable section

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
  {p : C(X, B)} {hp : IsProperMap p} {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

/-- An additive period on each fiber that is holomorphic on local sections. -/
structure IntegralPeriods (p : C(X, B)) (hp : IsProperMap p) (U : Opens B) where
  value : ∀ b : U, fiberCohomology p b.val ℤ →+ ℂ
  holomorphic : ∀ {V : Opens B} (e : V ≤ U) (t : integralFirstSections p V),
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun b : V ↦ value ⟨b.val, e b.property⟩
      (integralFirstValue p hp b.val b.property t))

namespace IntegralPeriods

variable (P : IntegralPeriods p hp U) {s : integralFirstSections p U}

def period (e : V ≤ U) (t : integralFirstSections p V) : HolomorphicFunction ℂ V :=
  ⟨_, P.holomorphic e t⟩

/-- The first generator has period one. The second period is never real. -/
structure IsNormalized (s : integralFirstSections p U) : Prop where
  primitive : IsPrimitiveIntegralSection p hp s
  one : ∀ b : U, P.value b (integralFirstValue p hp b.val b.property s) = 1
  nonreal : ∀ (b : U) d, IsIntegerBasisPair (integralFirstValue p hp b.val b.property s) d →
    (P.value b d).im ≠ 0

theorem period_apply (e : V ≤ U) (t : integralFirstSections p V) (b : V) :
    P.period e t b = P.value ⟨b.val, e b.property⟩ (integralFirstValue p hp b.val b.property t) :=
  rfl

end IntegralPeriods

end ComplexGeometry
