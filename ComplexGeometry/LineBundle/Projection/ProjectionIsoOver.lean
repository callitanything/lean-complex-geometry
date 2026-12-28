module

public import ComplexGeometry.LineBundle.Tensor.ImageFrame
public import ComplexGeometry.Sheaf.DirectImage.Local.LocalEquivSquare

/-!
# Local projection formula for a higher direct image represented by a line
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer Oka.Grauert.Locality
open HolomorphicModule OpenImage

namespace LineCocycle

variable {E F ι κ ν : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y] {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  (K : LineCocycle E X κ) (L : LineCocycle F Y ι) (q : ℕ)
  {U V : Opens Y} {i j : ι}

local notation "res" => Oka.Stein.Open.restrict

variable {R : LineCocycle F Y ν} (φ : R.moduleSheaf ≅ higherDirectImage hp K.moduleSheaf q)

/-- Change frames on both sides of the projection formula. -/
def projectionIsoOver (i : ι) :
    res (L.domain i) (R.tensor L).moduleSheaf ≅
      res (L.domain i) (higherDirectImage hp (K.tensor (L.pullback hp)).moduleSheaf q) :=
  ((R.tensorFrameIsoOver L (i := i) le_rfl).symm ≪≫ (resF (L.domain i) _).mapIso φ) ≪≫
    K.tensorImageFrameIso hp L q (i := i) le_rfl

theorem projectionIsoOver_apply (h : U ≤ L.domain i) (s : R.sectionsOn U) :
    equivOn (K.projectionIsoOver hp L q φ i) h (R.tensorFrameEquiv L h s) =
      equivOn (K.tensorImageFrameIso hp L q h) le_rfl (φ.hom.val.app (op U) s) := by
  have he := equivOn_square (R.tensorFrameIsoOver L (i := i) le_rfl) φ
    (K.tensorImageFrameIso hp L q (i := i) le_rfl) h s
  refine Eq.trans ?_ (he.trans (K.tensorImageFrameIso_res hp L q (i := i) le_rfl h _))
  exact congrArg (equivOn (K.projectionIsoOver hp L q φ i) h)
    (R.equivOn_tensorFrameIsoOver L (i := i) le_rfl h s).symm

theorem projectionIsoOver_agree (hi : U ≤ L.domain i) (hj : U ≤ L.domain j)
    (s : (R.tensor L).sectionsOn U) :
    equivOn (K.projectionIsoOver hp L q φ i) hi s =
      equivOn (K.projectionIsoOver hp L q φ j) hj s := by
  obtain ⟨t,rfl⟩ := (R.tensorFrameEquiv L hi).surjective s
  erw [K.projectionIsoOver_apply hp L q φ hi,
    K.tensorImageFrameIso_change hp L q hi hj, R.tensorFrameEquiv_change L hi hj]
  erw [map_smul, K.projectionIsoOver_apply hp L q φ hj]

end LineCocycle

end ComplexGeometry
