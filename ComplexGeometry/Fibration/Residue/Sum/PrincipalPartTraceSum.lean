module

import ComplexGeometry.Divisor.Jet.DivisorLiftSum
import ComplexGeometry.Fibration.Residue.Trace.OpenResidueSwap
public import ComplexGeometry.Fibration.Residue.PrincipalParts.Trace
public import ComplexGeometry.Fibration.Residue.PrincipalParts.Sequence
public import ComplexGeometry.Fibration.Residue.Sum.StructureResidueSum
public import ComplexGeometry.Sheaf.StructureResolution.StructureLift
import ComplexGeometry.Fibration.Residue.Trace.ResidueSwap

/-!
# Reading a horizontal trace as a sum of simple residues
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality
open HolomorphicOpen

namespace StructureResolution

variable {X : Type} [TopologicalSpace X] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  {T : Opens X}

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

open LineCocycle

variable {ι : Type} {L : LineCocycle E T ι} {s : L.sections}
  {q : ∀ y, moduleStalk (quotient E X) y}
  {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {k : C → T} (hk : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ k)
  {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  {j : D → T} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hs : IsDefiningSection s (range j))
  (he : Topology.IsClosedEmbedding j)
  (hd : ∀ y, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  [T2Space D] {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : T → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hf : ∀ b, ((p ∘ j) ⁻¹' {b}).Finite)
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (η : (canonicalLine E T).sections)
  (U : Opens B) (t : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U))
  (b : U)
  (hc : ∀ x, p (k x) = b.val) (hin : Function.Injective k)
  (hdi : ∀ x, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) k x))
  (hdp : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p (k x)))
  (hsur : ∀ x, p x = b.val → x ∈ range k)
  (ht : ∀ y, (p ∘ j) y = b.val → modelDifferential ℂ ℂ (p ∘ j) y 1 ≠ 0)

open LineCocycle.IsDefiningSection

include hin hsur ht in
/-- A horizontal trace computed on a regular fiber, with its representative
in the ambient quotient fixed. The horizontal projection need only be
unramified over the chosen value. -/
theorem IsLift.hasResidueSum_trace
    (h : IsLift (principalPartsInclusion s) (L.pullbackUnit hj)
      (V := fiberTube hp.continuous U) t q) :
    HasResidueSum q (Subtype.val ∘ k) (fiberOneForm e hp hk hc hdi hdp η).val
      ((show (canonicalLine ℂ B).sectionsOn U from
        action (principalPartsTrace hj hs e he hd hp hpr hf η) U t).val b) := by
  classical
  let W := fiberTube hp.continuous U
  have hz (y : D) := (hs.zero_iff (j y)).mpr (mem_range_self y)
  have hds (y : D) := hs.transverse (j y) (hz y)
  let ξ := residueFormOn e s hj hz hd hds W ((canonicalLine E T).toOpen W η) t
  let c := Function.extend (Subtype.val : fiberTube (hp.comp hj).continuous U → D) ξ.val 0
  have hξ (y : fiberTube (hp.comp hj).continuous U) : c y.val = ξ.val y :=
    Subtype.val_injective.extend_apply _ _ y
  let S := (hf b.val).toFinset
  have hS (y : D) : y ∈ S ↔ (p ∘ j) y = b.val := (hf b.val).mem_toFinset
  have heq : ((show (canonicalLine ℂ B).sectionsOn U from
      action (principalPartsTrace hj hs e he hd hp hpr hf η) U t).val b) =
      ∑ y ∈ S, c y / modelDifferential ℂ ℂ (p ∘ j) y 1 :=
    differentialTraceOn_apply (hp.comp hj) (hpr.isClosedMap.comp he.isClosedMap)
      hf U ξ b ht S hS c hξ
  rw [heq]
  have hW (x : C) : k x ∈ W := by
    change p (k x) ∈ U
    rw [hc]
    exact b.property
  refine h.hasResidueSum hk hj hs he hd t hW hin _ S ?_ (fun y ↦
    c y / modelDifferential ℂ ℂ (p ∘ j) y 1) ?_
  · intro y
    rw [hS]
    exact ⟨hsur (j y),fun ⟨x,hx⟩ ↦ (congrArg p hx).symm.trans (hc x)⟩
  · intro x y hxy hy
    have hty := ht y ((congrArg p hxy).symm.trans (hc x))
    refine ⟨(fiberJacobian_div_sectionDifferential e hp hk hc hdi hdp
      s hj hz hd hds hxy hty).1,?_⟩
    rw [show c y = ξ.val ⟨y,hy⟩ from hξ ⟨y,hy⟩]
    exact fiber_residue_eq_horizontalOn e hp hk hc hdi hdp s hj hz hd hds η W t
      (y := ⟨y,hy⟩) hxy hty

end StructureResolution

end ComplexGeometry
