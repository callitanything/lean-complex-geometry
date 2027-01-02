module

public import ComplexGeometry.Surface.Elliptic.Residue.LocalResiduePairing
public import ComplexGeometry.Surface.Elliptic.Fibers
import ComplexGeometry.Fibration.Residue.Pairing.PairingUnique
import ComplexGeometry.Surface.Elliptic.Residue.LocalResidue

/-!
# Local pairings at every value of a genus one fibration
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

variable [T2Space B] [PreconnectedSpace X] [PreconnectedSpace B] [Nontrivial B]
  (c : B) (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1)
  (b : B) {Z : Set X} (hz : IsClosed Z) (hf : (Z ∩ p ⁻¹' {b}).Finite)

include hc hg hz hf in
/-- At every value one can prescribe a closed obstacle meeting the fiber in
a finite set and obtain a pairing from a horizontal curve avoiding it. -/
theorem exists_localResiduePairing :
    ∃ a : LocalResiduePairing hp hpr e φ ρ, b ∈ up a.U a.W ∧
      a.D ⊆ Subtype.val ⁻¹' Zᶜ := by
  obtain ⟨_,_,_,U,hb,hu,i,h⟩ := exists_elliptic_local_residue hp hpr e c hd hc hg b hz hf φ
  obtain ⟨D,hD,hZ,_,hh⟩ := h U hb hu le_rfl
  obtain ⟨W,hw,hf',ψ,hψ,_⟩ := hh (A.localFrame i) (A.localFrame_ne_zero i)
  obtain ⟨u,⟨h,hn⟩,_⟩ := existsUnique_firstPairing hp ρ (A.localFrame_ne_zero i) hf' ψ hψ
  exact ⟨⟨U,W,D,hD,_,A.localFrame_ne_zero i,hf',u,hn,h⟩, ⟨⟨b,hb⟩,hw,rfl⟩,hZ⟩

end ComplexGeometry
