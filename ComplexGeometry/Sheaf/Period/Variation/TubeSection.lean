module

import ComplexGeometry.Sheaf.Fiber.Evaluation.FiberCoefficientLift
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantTubeEdge
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
import ComplexGeometry.Fibration.Tube.Comparison.TubeCycle
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# Representing a class on a tube by one holomorphic section
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite DirectImage
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  [T2Space M] [LocallyCompactSpace M] [StronglyLocallyContractibleSpace M] [SecondCountableTopology M]
  (hpr : IsProperMap p) {U : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext paracompact_open

include hpr in
set_option backward.isDefEq.respectTransparency false in
theorem exists_section_of_tube_class
    (x : RationalCohomology ↥(p ⁻¹' (U : Set B)) 1) :
    ∃ v : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) U,
      ∀ (b : B) (hb : b ∈ U) [ChartedSpace ℂ ↥(p ⁻¹' {b})]
        [ParacompactSpace ↥(p ⁻¹' {b})]
        (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ, E) ∞ (Subtype.val : ↥(p ⁻¹' {b}) → M)),
        (holomorphicFirstGerm hp hi (b := b) (fun z ↦ z.property)).app hb v =
          rationalToHolomorphic ℂ ↥(p ⁻¹' {b}) 1 (RationalCohomology.pullback
            (inclusionInTube (⟨p, hp.continuous⟩ : C(M,B)) (U := U) ⟨b, hb⟩) 1 x) := by
  let J := injectiveResolution (GX (TopCat.of M) ℚ)
  let p' : C(M, B) := ⟨p, hp.continuous⟩
  let hU := locallyContractible_open (Opens.comap p' U)
  let y := (RationalCohomology.sheafEquiv hU 1).symm x
  let c := (Rat.castHom ℂ).toAddMonoidHom
  refine ⟨localCoefficientSection hp c U (constantTubeEdge p' J U y), ?_⟩
  intro b hb _ _ hi
  let i := inclusionInTube p' (U := U) ⟨b,hb⟩
  let h := locallyContractible_of_real_model ℂ ↥(p ⁻¹' {b})
  rw [holomorphicFirstGerm_localCoefficientSection hp b hb hi hpr c,
    constantValue_constantTubeEdge]
  have H := RationalCohomology.sheafEquiv_pullConstant hU h i y
  rw [show RationalCohomology.sheafEquiv hU 1 y = x from AddEquiv.apply_symm_apply _ _] at H
  exact congrArg (Sheaf.H.map (constantToHolomorphic ℂ ↥(p ⁻¹' {b}) c) 1)
    ((RationalCohomology.sheafEquiv h 1).symm_apply_eq.mpr H.symm).symm

end ComplexGeometry
