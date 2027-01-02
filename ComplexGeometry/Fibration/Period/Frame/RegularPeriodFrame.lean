module

import ComplexGeometry.Fibration.Period.Frame.PeriodFrameCurve
import ComplexGeometry.Fibration.RegularValue.CodiscreteRegular
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import ComplexGeometry.Sheaf.Coefficient.Map.LocalIntegralMap
public import ComplexGeometry.Topology.Betti.Basic

/-!
# A global frame in the holomorphic direct image controls all regular periods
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

variable {E F : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  (e : E ≃ₗ[ℂ] F × ℂ) {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p)
  [CompactSpace B] [PreconnectedSpace B] (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

theorem exists_constantPeriodFrame_regularValues (a : B)
    (hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (ha : bettiNumber ↥(p ⁻¹' {a}) 1 = 2)
    {γ : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) ⊤}
    (hγ : HolomorphicModule.IsFrame (holomorphicFirstDirectImage hp) (U := ⊤)
      (moduleCohomologyZero _ (integralFirstToHolomorphic hp γ))) :
    let U := regularValueOpen e hp hpr
    ∃ (n : ℕ) (_ : 0 < n) (τ : ℂ) (_ : 0 < τ.im)
      (s t : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U),
      n • s = integralFirstRestrict (⟨p, hp.continuous⟩ : C(X, B)) (show U ≤ ⊤ from le_top) γ ∧
      IsIntegralFrame (⟨p, hp.continuous⟩ : C(X, B)) hpr s t ∧
      (show HolomorphicFunction ℂ U from ⟨fun _ ↦ τ, contMDiff_const⟩) •
        localIntegralToHolomorphic hp U s = localIntegralToHolomorphic hp U t := by
  let U := regularValueOpen e hp hpr
  have haU : a ∈ U := (mem_regularValueOpen e hp hpr a).mpr hd
  have hreg : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := by
    intro x hx
    exact (mem_regularValueOpen e hp hpr (p x)).mp hx x rfl
  have hconn : ∀ b : U, IsPreconnected (p ⁻¹' {b.val}) := by
    intro b
    exact hc b.val ((mem_regularValueOpen e hp hpr b.val).mp b.property)
  have hframe : HolomorphicModule.IsFrame (holomorphicFirstDirectImage hp)
      (localIntegralToHolomorphic hp U (integralFirstRestrict _ (show U ≤ ⊤ from le_top) γ)) := by
    rw [localIntegralToHolomorphic_restrict, localIntegralToHolomorphic_top]
    exact hγ.restrict le_top
  exact exists_constantPeriodFrame_curve e hp hpr hreg hconn hsurj
    (regularValueOpen_mem_codiscrete hp e hpr) ⟨a, haU⟩ ha hframe

end ComplexGeometry
