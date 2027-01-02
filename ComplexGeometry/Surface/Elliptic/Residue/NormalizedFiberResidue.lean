module

import ComplexGeometry.Surface.Residue.Horizontal.HorizontalTraceSum
public import ComplexGeometry.Fibration.Residue.FiberResidueValue
public import ComplexGeometry.Sheaf.StructureResolution.StructureLift
public import ComplexGeometry.Surface.Residue.Horizontal.HorizontalTrace
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper

/-!
# Normalizing the horizontal trace in the original base frames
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
  {ι : Type*} {A : LineCocycle ℂ B ι}
  (φ : A.moduleSheaf ⟶ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
  (s : A.sectionsOn U) (hs : s.val b.val ≠ 0)

include ht h hs in
/-- Cancel a nonzero value of the base frame. This removes all choices
on the direct image of the canonical bundle from the differential on the
fiber once the direct image morphism has been fixed. -/
theorem IsSmoothHorizontalCurve.hasFiberResidue {z : ℂ}
    (he : let η := canonicalOpenEquiv E (fiberTube hp.continuous U) (directApp hp φ U s)
          ((show (canonicalLine ℂ U).sectionsOn V from
            action (hD.trace (contMDiff_tubeProjection hp U) e
              (isProperMap_tubeProjection hp.continuous hpr U) η) V t).val b) =
                s.val b.val * z) :
    HasFiberResidue hp e φ q b.val.val hd z := by
  let F := regularFiberAtlas e hp b.val.val hd
  let := F.chartedSpace
  let := F.isManifold
  let η := canonicalOpenEquiv E (fiberTube hp.continuous U) (directApp hp φ U s)
  have ha := hD.hasResidueSum hp hpr e t b hd ht h η
  have hm := HasResidueSum.smul ha (s.val b.val)⁻¹
  have heq : (fun x : ↥(p ⁻¹' {b.val.val}) ↦
        (s.val b.val)⁻¹ * (fiberJacobian e Subtype.val p x * η.val (fiberToTube hp b.val x))) =
      fun x ↦ fiberJacobian e Subtype.val p x * (evaluationHom hp φ).val x.val := by
    funext x
    unfold η
    rw [canonicalOpenEquiv_apply,directApp_apply,tubeProjection_fiberToTube]
    change _ * (_ * ((evaluationHom hp φ).val x.val * _)) = _
    rw [← mul_assoc _ _ (s.val b.val),mul_comm _ (s.val b.val),inv_mul_cancel_left₀ hs]
  rw [heq,he,inv_mul_cancel_left₀ hs] at hm
  exact hm

end ComplexGeometry
