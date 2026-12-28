module

public import ComplexGeometry.Surface.Elliptic.Residue.LocalResiduePairing

/-!
# Lifting an ambient section of the first image to principal parts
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

/-- Lift a section of the first image on a prescribed ambient open and
compute the trace of the lift throughout a neighbourhood. -/
theorem exists_lift {T : Opens B} {b : B} (hb : b ∈ up a.U a.W)
    (ht : b ∈ T) (r : R.sectionsOn T) :
    let q := contMDiff_tubeProjection hp a.U
    let g := isProperMap_tubeProjection hp.continuous hpr a.U
    let η := canonicalOpenEquiv E (fibreTube hp.continuous a.U) (directApp hp φ.hom a.U a.s)
    ∃ (V : Opens a.U) (i : up a.U V ≤ T) (j : V ≤ a.W), b ∈ up a.U V ∧
      ∃ t : Sec (a.horizontal.parts q e) V,
        action (a.horizontal.boundary q e) V t =
          action (firstLineIso hp ρ a.U).hom V (R.restrictSections i r) ∧
        ∀ x : V, (show (canonicalLine ℂ a.U).sectionsOn V from
          action (a.horizontal.trace q e g η) V t).val x =
            a.u.val (upEquiv ℂ a.U a.W (Opens.inclusion j x)) * a.s.val x.val *
              r.val (Opens.inclusion i (upEquiv ℂ a.U V x)) := by
  let x := (upEquiv ℂ a.U a.W).symm ⟨b,hb⟩
  obtain ⟨V,i,j,hx,t,ht'⟩ := lift_firstLineIso hp ρ a.epi x.property ht r
  exact ⟨V,i,j,⟨x.val,hx,rfl⟩,t,ht',a.pairing j _ t ht'⟩

end LocalResiduePairing

end ComplexGeometry
