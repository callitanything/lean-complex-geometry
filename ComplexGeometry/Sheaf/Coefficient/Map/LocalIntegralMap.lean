module

public import ComplexGeometry.Sheaf.Coefficient.Map.LocalCoefficientSection
public import ComplexGeometry.Sheaf.Period.Integral.IntegralFirstSections

/-!
# The integral coefficient map on open subsets of a complex curve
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

variable {E : Type*} {X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {U V W : Opens B}

/-- The sheaf map on local sections, with the same coefficient inclusion
as the map on global cohomology classes. -/
abbrev localIntegralToHolomorphic (U : Opens B) :
    integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U →+ HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) U :=
  localCoefficientSection hp (Int.castRingHom ℂ).toAddMonoidHom U

theorem localIntegralToHolomorphic_restrict (e : V ≤ U)
    (s : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U) :
    localIntegralToHolomorphic hp V (integralFirstRestrict _ e s) =
      HolomorphicModule.restrict _ e (localIntegralToHolomorphic hp U s) :=
  localCoefficientSection_res hp (Int.castRingHom ℂ).toAddMonoidHom e s

theorem localIntegralToHolomorphic_top (s : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) ⊤) :
    localIntegralToHolomorphic hp ⊤ s =
      moduleCohomologyZero _ (integralFirstToHolomorphic hp s) :=
  localCoefficientSection_top hp (Int.castRingHom ℂ).toAddMonoidHom s

end ComplexGeometry
