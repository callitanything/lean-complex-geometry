module

public import ComplexGeometry.Fibration.Adjunction.FibreTubeJacobian
public import ComplexGeometry.Fibration.Residue.Sum.PrincipalPartTraceSum
public import ComplexGeometry.Surface.Residue.Horizontal.HorizontalTrace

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
  {U : Opens B} {D : Set (fibreTube hp.continuous U)}
  (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D)
  {q : ∀ y, moduleStalk (quotient E X) y} {V : Opens U}
  (t : Sec (hD.parts (contMDiff_tubeProjection hp U) e) V) (b : V)
  (hd : ∀ x, p x = b.val.val → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (ht : letI := hD.smooth.embeddedAtlas.chartedSpace
        ∀ y : D, tubeProjection hp.continuous U y.val = b.val →
          modelDifferential ℂ ℂ (tubeProjection hp.continuous U ∘
            (Subtype.val : D → fibreTube hp.continuous U)) y 1 ≠ 0)
  (h : letI := hD.smooth.embeddedAtlas.chartedSpace
       let j := hD.smooth.embeddedAtlas.contMDiff_val
       IsLift (principalPartsInclusion (hD.smooth.canonicalSection e))
         ((hD.smooth.line e).pullbackUnit j)
         (V := fibreTube (contMDiff_tubeProjection hp U).continuous V) t q)

include ht h in
/-- Evaluate a horizontal trace on the original level set, with the
original fibre inclusion and the given ambient representative. -/
theorem IsSmoothHorizontalCurve.hasResidueSum
    (η : (canonicalLine E (fibreTube hp.continuous U)).sections) :
    let F := regularFibreAtlas e hp b.val.val hd
    letI := F.chartedSpace
    letI := F.isManifold
    HasResidueSum q (Subtype.val : ↥(p ⁻¹' {b.val.val}) → X)
      (fun x ↦ fibreJacobian e Subtype.val p x * η.val (fibreToTube hp b.val x))
      ((show (canonicalLine ℂ U).sectionsOn V from
        action (hD.trace (contMDiff_tubeProjection hp U) e
          (isProperMap_tubeProjection hp.continuous hpr U) η) V t).val b) := by
  let F := regularFibreAtlas e hp b.val.val hd
  let := F.chartedSpace
  let := F.isManifold
  let := hD.smooth.embeddedAtlas.chartedSpace
  let := hD.smooth.embeddedAtlas.isManifold
  let g := contMDiff_tubeProjection hp U
  let k := fibreToTube hp b.val
  have hk := contMDiff_fibreToTube hp b.val F.contMDiff_val
  have hi := (isEmbedding_fibreToTube hp b.val).injective
  have hr (x) (hx : tubeProjection hp.continuous U x = b.val) : x ∈ range k := by
    unfold k
    rw [range_fibreToTube]
    exact hx
  have hdi (x) := injective_mfderiv_fibreToTube hp b.val F.contMDiff_val x
    (F.injective_mfderiv_val x)
  have hdp (x) := surjective_mfderiv_tubeProjection hp (k x) (hd x.val x.property)
  have hc := tubeProjection_fibreToTube hp b.val
  have ha := IsLift.hasResidueSum_trace (s := hD.smooth.canonicalSection e)
    hk hD.smooth.embeddedAtlas.contMDiff_val (hD.defining e)
    hD.smooth.closed.isClosedEmbedding_subtypeVal hD.smooth.embeddedAtlas.injective_mfderiv_val
    g (isProperMap_tubeProjection hp.continuous hpr U) hD.finite_preimage e η V t b
    hc hi hdi hdp hr ht h
  have hf : (fibreOneForm e g hk hc hdi hdp η).val =
      fun x ↦ fibreJacobian e (Subtype.val : ↥(p ⁻¹' {b.val.val}) → X) p x *
        η.val (fibreToTube hp b.val x) := by
    funext x
    rw [fibreOneForm_apply,fibreJacobian_fibreToTube hp b.val F.contMDiff_val]
  rw [hf] at ha
  exact ha

end ComplexGeometry
