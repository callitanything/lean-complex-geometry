module

import ComplexGeometry.Surface.Residue.Evaluation.PuncturedTraceSum
import ComplexGeometry.Surface.Elliptic.Residue.CommonResidueLift
public import ComplexGeometry.Fibration.Residue.FiberResidueValue
public import ComplexGeometry.Surface.Elliptic.Residue.LocalResiduePairing
import ComplexGeometry.Fibration.RegularValue.CodiscreteRegular

/-!
# A fixed first-image section in any local pairing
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

/-- On a punctured neighborhood the value of the local map applied to
a fixed first-image section is a sum on the original regular fiber. -/
theorem eventually_hasFiberResidue {T : Opens B} {b : B} (hb : b ∈ up a.U a.W)
    (ht : b ∈ T) (r : R.sectionsOn T)
    (w : Sec (quotient E X) (fiberTube hp.continuous T))
    (hw : action (StructureResolution.boundary hp) T w = action ρ.hom T r) :
    ∀ᶠ y in 𝓝[≠] b, ∃ (hy : y ∈ up a.U a.W) (hr : y ∈ T)
      (hd : ∀ x, p x = y → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)),
      HasFiberResidue hp e φ.hom (sectionFamily (quotient E X) w) y hd
        (a.u.val ⟨y,hy⟩ * r.val ⟨y,hr⟩) := by
  obtain ⟨V,i,j,hv,t,hl,he⟩ := a.exists_common_lift hb ht r w hw
  let c := (upEquiv ℂ a.U V).symm ⟨b,hv⟩
  let z (u : V) := a.u.val (upEquiv ℂ a.U a.W (Opens.inclusion j u)) *
    r.val (Opens.inclusion i (upEquiv ℂ a.U V u))
  have hsum := a.horizontal.eventually_hasFiberResidue hp hpr e t c hl φ.hom a.s a.frame z
    (fun u ↦ (he u).trans (by unfold z; rw [mul_comm _ (a.s.val u.val),mul_assoc]))
  have hd : ∀ᶠ y in 𝓝[≠] b, ∀ x, p x = y → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mp (eventually_regularValue_curve hp hpr.isClosedMap) b
  change ∀ᶠ y in 𝓝[≠] b, _ at hsum
  filter_upwards [hsum,hd] with y hy hdy
  obtain ⟨u,rfl,hu⟩ := hy
  exact ⟨⟨u.val,j u.property,rfl⟩,i ⟨u.val,u.property,rfl⟩,hdy,hu hdy⟩

end LocalResiduePairing

end ComplexGeometry
