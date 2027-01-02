module

import ComplexGeometry.Fibration.Tube.Filling.FilledFrame
import ComplexGeometry.Sheaf.Period.Integral.IntegralSectionLift
import ComplexGeometry.Fibration.PuncturedDisc.RegularDiscCover
public import ComplexGeometry.Fibration.IntegralFrame.RegularIntegralValue
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology
import ComplexGeometry.Fibration.LocalProduct.RegularFiberContractible
import ComplexGeometry.Fibration.LocalProduct.RegularProducts
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# A single rational class inducing the prescribed integral section on every regular fiber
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

theorem existsUnique_rationalClass_tube_of_integralFrame
    (z : integralFirstSections (⟨p, hp.continuous⟩ : C(M, B)) V) :
    ∃! α : RationalCohomology (fiberTube hp.continuous U) 1,
      ∀ (a : U) (ha : a.val ∈ V),
        RationalCohomology.pullback (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a) 1 α =
          regularIntegralValue hp hpr hs hd ⟨a.val, ha⟩ z := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let : StronglyLocallyContractibleSpace M := stronglyLocallyContractible_of_real_model E M
  let : SecondCountableTopology U := e.secondCountableTopology
  let : SecondCountableTopology ↥(U ⊓ V : Opens B) :=
    (Topology.IsEmbedding.inclusion (show (U ⊓ V : Set B) ⊆ U from inter_subset_left)).secondCountableTopology
  let : PathConnectedSpace ↥(U ⊓ V : Opens B) := pathConnectedSpace_disc_inter e b i
  let p' : C(M, B) := ⟨p, hp.continuous⟩
  let hF : ∀ a : V, LocallyContractibleSpace ↥(p' ⁻¹' {a.val}) := fun a ↦
    locallyContractible_regularFiber hp a.val (hs a.val) (fun x hx ↦ hd x (hx.symm ▸ a.property))
  let hprod := hasLocalProducts_tube hp hpr hs (U := U ⊓ V) (fun x hx ↦ hd x hx.2)
  obtain ⟨a⟩ := nonempty_disc_inter e b i
  have hbij := bijective_rationalPullback_inclusionInTube_of_integralFrame hp hpr hs e hd h b i hc hi
    (⟨a.val, a.property.1⟩ : U) a.property.2
  obtain ⟨α, hα, huniq⟩ := existsUnique_rationalClass_of_integralSection p' hpr hF
    (inf_le_right : U ⊓ V ≤ V) (inf_le_left : U ⊓ V ≤ U) hprod a hbij z
  refine ⟨α, ?_, ?_⟩
  · intro c hc'
    exact hα ⟨c.val, c.property, hc'⟩
  · intro β hβ
    apply huniq β
    intro c
    exact hβ ⟨c.val, c.property.1⟩ c.property.2

end ComplexGeometry
