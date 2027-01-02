module

import ComplexGeometry.Sheaf.StructureResolution.FirstLineCommonLift
public import ComplexGeometry.Surface.Elliptic.Residue.LocalResiduePairing
public import ComplexGeometry.Sheaf.StructureResolution.StructureLift
import ComplexGeometry.Manifold.Embedding.EmbeddedDifferential

/-!
# A principal part representing a local frame and a fixed ambient lift
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Oka.Grauert.Locality Oka.Stein.Open
open LineCocycle HolomorphicOpen

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space X]
  {p : X → B} {hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p}
  {hpr : IsProperMap p} {e : E ≃ₗ[ℂ] ℂ × ℂ}
  {ι κ : Type*} {A : LineCocycle ℂ B ι} {R : LineCocycle ℂ B κ}
  {φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf}
  {ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp}

open Oka.Transfer

namespace LocalResiduePairing

variable (a : LocalResiduePairing hp hpr e φ ρ)

open StructureResolution

/-- The formula for the local pairing and a comparison with a fixed
representative hold for the same principal part. -/
theorem exists_common_lift {T : Opens B} {b : B} (hb : b ∈ up a.U a.W)
    (ht : b ∈ T) (r : R.sectionsOn T)
    (w : Sec (quotient E X) (fiberTube hp.continuous T))
    (hw : action (StructureResolution.boundary hp) T w = action ρ.hom T r) :
    let q := contMDiff_tubeProjection hp a.U
    let g := isProperMap_tubeProjection hp.continuous hpr a.U
    let η := canonicalOpenEquiv E (fiberTube hp.continuous a.U) (directApp hp φ.hom a.U a.s)
    letI := a.horizontal.smooth.embeddedAtlas.chartedSpace
    let jD := a.horizontal.smooth.embeddedAtlas.contMDiff_val
    ∃ (V : Opens a.U) (i : up a.U V ≤ T) (j : V ≤ a.W), b ∈ up a.U V ∧
      ∃ t : Sec (a.horizontal.parts q) V,
        IsLift (principalPartsInclusion (a.horizontal.smooth.canonicalSection))
          ((a.horizontal.smooth.line).pullbackUnit jD)
          (V := fiberTube q.continuous V) t (sectionFamily (quotient E X) w) ∧
        ∀ x : V, (show (canonicalLine ℂ a.U).sectionsOn V from
          action (a.horizontal.trace q e g η) V t).val x =
            a.u.val (upEquiv ℂ a.U a.W (Opens.inclusion j x)) * a.s.val x.val *
              r.val (Opens.inclusion i (upEquiv ℂ a.U V x)) := by
  let x := (upEquiv ℂ a.U a.W).symm ⟨b,hb⟩
  let := a.horizontal.smooth.embeddedAtlas.chartedSpace
  let := a.horizontal.smooth.embeddedAtlas.isManifold
  have h := a.horizontal.defining.shortExact_principalPartsSequence
    a.horizontal.smooth.embeddedAtlas.contMDiff_val
    a.horizontal.smooth.closed.isClosedEmbedding_subtypeVal
    a.horizontal.smooth.embeddedAtlas.injective_mfderiv_val
  obtain ⟨V,i,j,hx,t,hδ,hl⟩ :=
    StructureResolution.exists_common_lift hp a.U h ρ a.epi x.property ht r w hw
  exact ⟨V,i,j,⟨x.val,hx,rfl⟩,t,hl,a.pairing j _ t hδ⟩

end LocalResiduePairing

end ComplexGeometry
