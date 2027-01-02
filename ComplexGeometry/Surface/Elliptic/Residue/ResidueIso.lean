module

import ComplexGeometry.Surface.Elliptic.Residue.ResiduePairingGluing
import ComplexGeometry.Surface.Elliptic.Residue.LocalPairing
public import ComplexGeometry.Surface.Elliptic.Fibers
public import ComplexGeometry.Surface.Elliptic.Residue.LocalResiduePairing

/-!
# The residue isomorphism of the two image lines in genus one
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
  [T2Space B] [PreconnectedSpace X] [PreconnectedSpace B] [Nontrivial B]
  (c : B) (hd : ∀ x, p x = c → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1)

include hpr hc hg

/-- The canonical direct image is the dual of the first image of the
structure sheaf with values in the canonical bundle of the base.
For the two chosen presentations and the given model identification,
the isomorphism is characterized by all the local residue maps. -/
theorem existsUnique_elliptic_residue_iso
    (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
    (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp) :
    ∃! f : A.Iso (R.homLine (canonicalLine ℂ B)),
      ∀ (a : LocalResiduePairing hp hpr e φ ρ) (b : up a.U a.W),
        f.hom.val b.val = a.u.val b := by
  apply LocalResiduePairing.existsUnique_iso hp hpr e φ ρ
  intro b
  obtain ⟨a,hb,_⟩ := exists_localResiduePairing hp hpr e φ ρ c hd hc hg b
    isClosed_empty (by simp)
  exact ⟨a,hb⟩

/-- The isomorphism class of the two lines without the local formula. -/
theorem elliptic_residue_iso
    (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
    (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp) :
    Nonempty (A.Iso (R.homLine (canonicalLine ℂ B))) :=
  (existsUnique_elliptic_residue_iso hp hpr e c hd hc hg φ ρ).exists.nonempty

end ComplexGeometry
