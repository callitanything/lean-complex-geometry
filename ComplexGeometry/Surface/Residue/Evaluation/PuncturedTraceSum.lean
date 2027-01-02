module

import ComplexGeometry.Surface.Elliptic.Residue.NormalizedFiberResidue
import ComplexGeometry.Fibration.PuncturedDisc.OpenPuncturedTransfer
public import ComplexGeometry.Fibration.Residue.FiberResidueValue
public import ComplexGeometry.Sheaf.StructureResolution.StructureLift
public import ComplexGeometry.Surface.Residue.Horizontal.HorizontalTrace
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper

/-!
# Regular fiber residues near every base point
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
  (h : letI := hD.smooth.embeddedAtlas.chartedSpace
       let j := hD.smooth.embeddedAtlas.contMDiff_val
       IsLift (principalPartsInclusion (hD.smooth.canonicalSection))
         ((hD.smooth.line).pullbackUnit j)
         (V := fiberTube (contMDiff_tubeProjection hp U).continuous V) t q)
  {ι : Type*} {A : LineCocycle ℂ B ι}
  (φ : A.moduleSheaf ⟶ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
  (s : A.sectionsOn U) (hs : ∀ y, s.val y ≠ 0)

include h hs in
/-- The normalized trace formula holds at all nearby punctured regular
values of the original base, including when the center is a branch value
of the horizontal projection. -/
theorem IsSmoothHorizontalCurve.eventually_hasFiberResidue (z : V → ℂ)
    (he : let η := canonicalOpenEquiv E (fiberTube hp.continuous U) (directApp hp φ U s)
          ∀ u : V, ((show (canonicalLine ℂ U).sectionsOn V from
            action (hD.trace (contMDiff_tubeProjection hp U) e
              (isProperMap_tubeProjection hp.continuous hpr U) η) V t).val u) =
                s.val u.val * z u) :
    ∀ᶠ y in 𝓝[≠] b.val.val, ∃ u : V, u.val.val = y ∧
      ∀ hd : ∀ x, p x = u.val.val → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x),
        HasFiberResidue hp e φ q u.val.val hd (z u) := by
  let := hD.smooth.embeddedAtlas.chartedSpace
  let := hD.smooth.embeddedAtlas.isManifold
  have ht := eventually_regular_of_finite_curve_map
    ((contMDiff_tubeProjection hp U).comp hD.smooth.embeddedAtlas.contMDiff_val)
    ((isProperMap_tubeProjection hp.continuous hpr U).isClosedMap.comp
      hD.smooth.closed.isClosedEmbedding_subtypeVal.isClosedMap)
    hD.finite_preimage b.val
  have hv : ∀ᶠ y in 𝓝[≠] b.val, y ∈ V :=
    (V.isOpen.eventually_mem b.property).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_nhdsNE_open_val (hv.and ht)] with y hy
  obtain ⟨u,rfl,hu,ht'⟩ := hy
  exact ⟨⟨u,hu⟩,rfl,fun hd ↦ hD.hasFiberResidue hp hpr e t ⟨u,hu⟩ hd ht' h φ s (hs u)
    (he ⟨u,hu⟩)⟩

end ComplexGeometry
