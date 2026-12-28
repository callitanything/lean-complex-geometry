module

public import ComplexGeometry.Fibration.Residue.Sum.StructureResidueSum
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.RegularFibre.Basic
public import ComplexGeometry.Fibration.Adjunction.FibreJacobian

/-!
# A regular fibre residue in the preferred base frames
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Oka.Transfer Oka.Stein.Open
open StructureResolution LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {ι : Type*} {A : LineCocycle ℂ B ι}
  (φ : A.moduleSheaf ⟶ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
  (q : ∀ y, moduleStalk (quotient E X) y) (b : B)
  (hd : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))

/-- The sum on a regular fibre in the preferred frames on the original
base. The differential is obtained directly from the evaluation map. -/
def HasFibreResidue (z : ℂ) : Prop :=
  let F := regularFibreAtlas e hp b hd
  letI := F.chartedSpace
  letI := F.isManifold
  HasResidueSum q (Subtype.val : ↥(p ⁻¹' {b}) → X)
    (fun x ↦ fibreJacobian e Subtype.val p x * (evaluationHom hp φ).val x.val) z

variable {hp e φ q b hd}

theorem HasFibreResidue.unique [T2Space X] (hk : IsCompact (p ⁻¹' {b}))
    {z w : ℂ} (hz : HasFibreResidue hp e φ q b hd z)
    (hw : HasFibreResidue hp e φ q b hd w) : z = w := by
  let F := regularFibreAtlas e hp b hd
  let := F.chartedSpace
  let := F.isManifold
  let := isCompact_iff_compactSpace.mp hk
  exact HasResidueSum.unique F.contMDiff_val hz hw

end ComplexGeometry
