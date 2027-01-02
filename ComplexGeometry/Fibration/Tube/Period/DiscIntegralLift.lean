module

import ComplexGeometry.Fibration.Tube.Period.DiscRationalLift
import ComplexGeometry.Fibration.Tube.Disc.FiniteDiscHomology
import ComplexGeometry.Fibration.Tube.Period.TubeClassMultiple
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Fibration.Tube.Integral.IntegralTubeEdge
import ComplexGeometry.Fibration.LocalProduct.RegularFiberContractible
import ComplexGeometry.Fibration.Tube.Comparison.TubeCycle
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# Simultaneous integral realizations on a disc with irreducible central fiber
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

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  {U : Opens B} (e : ↥U ≃ₜ ℂ) [SecondCountableTopology M]
  {V : Opens B} (hd : ∀ x, p x ∈ V → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  {s t : integralFirstSections (⟨p, hp.continuous⟩ : C(M, B)) V}
  (h : IsIntegralFrame (⟨p, hp.continuous⟩ : C(M, B)) hpr s t)

attribute [local instance] push_leftExact push_additive enough has_ext

include hs e hd h

variable (b : U) (i : ∀ y ∈ U, y ≠ b.val → y ∈ V)
  (hc : ∀ y ∈ U, IsPreconnected (p ⁻¹' {y}))
  (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b.val}))

include i hc hi

theorem exists_integralTubeClasses_of_integralFrame
    {ι : Type*} [Finite ι] (z : ι → integralFirstSections (⟨p, hp.continuous⟩ : C(M, B)) V) :
    ∃ (n : ℕ) (_ : 0 < n) (x : ι → integralTubeClasses (⟨p, hp.continuous⟩ : C(M, B)) U),
      ∀ j (a : U) (ha : a.val ∈ V),
        BaseMap.pullConstant
            (TopCat.ofHom (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) ℤ 1 (x j) =
          n • integralFirstValue (⟨p, hp.continuous⟩ : C(M, B)) hpr a.val ha (z j) := by
  classical
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let : StronglyLocallyContractibleSpace M := stronglyLocallyContractible_of_real_model E M
  let : ParacompactSpace (fiberTube hp.continuous U) := DirectImage.paracompact_open _
  let : Module.Finite ℤ (FirstHomology (fiberTube hp.continuous U)) :=
    moduleFinite_firstHomology_disc hp hpr hs e b (fun x hx hne ↦ hd x (i _ hx hne)) hc
  let hF : ∀ a : V, LocallyContractibleSpace ↥(p ⁻¹' {a.val}) := fun a ↦
    locallyContractible_regularFiber hp a.val (hs a.val) (fun x hx ↦ hd x (hx.symm ▸ a.property))
  choose α hα using fun j ↦
    (existsUnique_rationalClass_tube_of_integralFrame hp hpr hs e hd h b i hc hi (z j)).exists
  exact exists_integralTubeClasses_of_rational ⟨p, hp.continuous⟩ hpr
    (DirectImage.locallyContractible_open _) hF z α hα

end ComplexGeometry
