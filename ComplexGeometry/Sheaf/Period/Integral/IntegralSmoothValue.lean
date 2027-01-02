module

import ComplexGeometry.Sheaf.Coefficient.Map.CoefficientFiberValue
public import ComplexGeometry.Sheaf.InverseImage.Restriction.RestrictionSmooth
public import ComplexGeometry.Sheaf.Coefficient.Map.CoefficientFirstToHolomorphic

/-!
# From an integral class on the reduced fiber to a smooth fiber value
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

set_option backward.isDefEq.respectTransparency false

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
  {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)

attribute [local instance] push_leftExact push_additive enough has_ext

variable {P : Type} [AddCommGroup P] (c : P →+ ℂ)

variable [T2Space M] (hproper : IsProperMap f) (b : N)
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [ChartedSpace D ↥(f ⁻¹' {b})]
  (hi : ContMDiff 𝓘(ℂ, D) 𝓘(ℂ, E) ∞ (Subtype.val : (f ⁻¹' {b}) → M))

omit [TopologicalSpace N] [T2Space M] in
theorem restrictionsToFunctions_constant :
    constantToRestrictions E (f ⁻¹' {b}) c ≫ restrictionsToFunctions hi =
      constantToHolomorphic D ↥(f ⁻¹' {b}) c := by
  ext U s
  rfl

theorem holomorphicFirstValue_integralFirstToHolomorphic_eq_edge
    (x : holomorphicCohomology E M 1)
    (s : integralFirstSections (⟨f, hf.continuous⟩ : C(M, N)) ⊤)
    (hx : holomorphicRestriction E (f ⁻¹' {b}) 1 x =
      Sheaf.H.map (constantToRestrictions E (f ⁻¹' {b}) (Int.castRingHom ℂ).toAddMonoidHom) 1
        (integralFirstValue (⟨f, hf.continuous⟩ : C(M, N)) hproper b (U := ⊤) trivial s)) :
    holomorphicFirstValue hf hi (b := b) (fun z ↦ z.property)
        (integralFirstToHolomorphic hf s) =
      holomorphicFirstValue hf hi (b := b) (fun z ↦ z.property) (holomorphicFirstEdge hf x) := by
  rw [holomorphicFirstValue_integralFirstToHolomorphic hf hproper b hi,
    holomorphicFirstValue_edge, holomorphicCohomologyPullback_restriction hi, hx,
    ← Sheaf.H.map_comp_apply, restrictionsToFunctions_constant]

end ComplexGeometry
