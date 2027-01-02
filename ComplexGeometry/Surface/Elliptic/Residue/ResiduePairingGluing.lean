module

import ComplexGeometry.Surface.Elliptic.Residue.ResiduePairingAgreement
public import ComplexGeometry.Surface.Elliptic.Residue.LocalResiduePairing

/-!
# Gluing the residue pairing of the two image lines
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
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {ι κ : Type*} {A : LineCocycle ℂ B ι} {R : LineCocycle ℂ B κ}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
  (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)

/-- The local maps glue if there is a local pairing at each point.
Uniqueness is relative to the residue formula. -/
theorem LocalResiduePairing.existsUnique_iso
    (hc : ∀ b : B, ∃ a : LocalResiduePairing hp hpr e φ ρ, b ∈ up a.U a.W) :
    ∃! f : A.Iso (R.homLine (canonicalLine ℂ B)),
      ∀ (a : LocalResiduePairing hp hpr e φ ρ) (b : up a.U a.W),
        f.hom.val b.val = a.u.val b := by
  choose a ha using hc
  let u (b : B) := (a b).u.val ⟨b,ha b⟩
  have hu (d : LocalResiduePairing hp hpr e φ ρ) (b : up d.U d.W) :
      u b.val = d.u.val b := (a b.val).agree d (ha b.val) b.property
  have hm : u ∈ (A.homLine (R.homLine (canonicalLine ℂ B))).sections := by
    apply mem_sections_of_locally
    intro b
    refine ⟨up (a b).U (a b).W,ha b,?_⟩
    rw [show u ∘ Subtype.val = (a b).u.val from funext (hu _)]
    exact (a b).u.property
  refine ⟨⟨⟨u,hm⟩,fun b ↦ (a b).ne_zero ⟨b,ha b⟩⟩,hu,?_⟩
  intro f hf
  exact Iso.ext (Subtype.ext (funext fun b ↦ hf (a b) ⟨b,ha b⟩))

end ComplexGeometry
