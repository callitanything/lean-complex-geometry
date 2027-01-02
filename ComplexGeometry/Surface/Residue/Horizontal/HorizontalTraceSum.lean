module

import ComplexGeometry.Fibration.Adjunction.FiberTubeJacobian
import ComplexGeometry.Fibration.Residue.Sum.PrincipalPartTraceSum
public import ComplexGeometry.Surface.Residue.Horizontal.HorizontalTrace
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Fibration.Residue.Sum.StructureResidueSum
public import ComplexGeometry.Sheaf.StructureResolution.StructureLift
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper

/-!
# Horizontal trace on the ambient level set
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Oka.Transfer Oka.Stein.Open
open StructureResolution LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {U : Opens B} {D : Set (fiberTube hp.continuous U)}
  (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D)
  {q : ∀ y, moduleStalk (quotient E X) y} {V : Opens U}
  (t : Sec (hD.parts (contMDiff_tubeProjection hp U)) V) (b : V)
  (hd : ∀ x, p x = b.val.val → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (ht : letI := hD.smooth.embeddedAtlas.chartedSpace
        ∀ y : D, tubeProjection hp.continuous U y.val = b.val →
          modelDifferential ℂ ℂ (tubeProjection hp.continuous U ∘
            (Subtype.val : D → fiberTube hp.continuous U)) y 1 ≠ 0)
  (h : letI := hD.smooth.embeddedAtlas.chartedSpace
       let j := hD.smooth.embeddedAtlas.contMDiff_val
       IsLift (principalPartsInclusion (hD.smooth.canonicalSection))
         ((hD.smooth.line).pullbackUnit j)
         (V := fiberTube (contMDiff_tubeProjection hp U).continuous V) t q)

include ht h in
/-- Evaluate a horizontal trace on the original level set, with the
original fiber inclusion and the given ambient representative. -/
theorem IsSmoothHorizontalCurve.hasResidueSum
    (η : (canonicalLine E (fiberTube hp.continuous U)).sections) :
    let F := regularFiberAtlas e hp b.val.val hd
    letI := F.chartedSpace
    letI := F.isManifold
    HasResidueSum q (Subtype.val : ↥(p ⁻¹' {b.val.val}) → X)
      (fun x ↦ fiberJacobian e Subtype.val p x * η.val (fiberToTube hp b.val x))
      ((show (canonicalLine ℂ U).sectionsOn V from
        action (hD.trace (contMDiff_tubeProjection hp U) e
          (isProperMap_tubeProjection hp.continuous hpr U) η) V t).val b) := by
  let F := regularFiberAtlas e hp b.val.val hd
  let := F.chartedSpace
  let := F.isManifold
  let := hD.smooth.embeddedAtlas.chartedSpace
  let := hD.smooth.embeddedAtlas.isManifold
  let g := contMDiff_tubeProjection hp U
  let k := fiberToTube hp b.val
  have hk := contMDiff_fiberToTube hp b.val F.contMDiff_val
  have hi := (isEmbedding_fiberToTube hp b.val).injective
  have hr (x) (hx : tubeProjection hp.continuous U x = b.val) : x ∈ range k := by
    unfold k
    rw [range_fiberToTube]
    exact hx
  have hdi (x) := injective_mfderiv_fiberToTube hp b.val F.contMDiff_val x
    (F.injective_mfderiv_val x)
  have hdp (x) := surjective_mfderiv_tubeProjection hp (k x) (hd x.val x.property)
  have hc := tubeProjection_fiberToTube hp b.val
  have ha := IsLift.hasResidueSum_trace (s := hD.smooth.canonicalSection)
    hk hD.smooth.embeddedAtlas.contMDiff_val hD.defining
    hD.smooth.closed.isClosedEmbedding_subtypeVal hD.smooth.embeddedAtlas.injective_mfderiv_val
    g (isProperMap_tubeProjection hp.continuous hpr U) hD.finite_preimage e η V t b
    hc hi hdi hdp hr ht h
  have hf : (fiberOneForm e g hk hc hdi hdp η).val =
      fun x ↦ fiberJacobian e (Subtype.val : ↥(p ⁻¹' {b.val.val}) → X) p x *
        η.val (fiberToTube hp b.val x) := by
    funext x
    rw [fiberOneForm_apply,fiberJacobian_fiberToTube hp b.val F.contMDiff_val]
  rw [hf] at ha
  exact ha

end ComplexGeometry
