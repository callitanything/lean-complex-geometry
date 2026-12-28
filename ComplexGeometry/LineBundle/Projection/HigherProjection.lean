module

public import ComplexGeometry.LineBundle.Projection.ProjectionIsoOver
public import ComplexGeometry.Sheaf.Module.Gluing.GlueOpenIso

/-!
# The projection formula in every degree represented by a line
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

variable {R : LineCocycle F Y ν} (φ : R.moduleSheaf ≅ higherDirectImage hp K.moduleSheaf q)

/-- Projection formula when the given higher direct image of a line
bundle is represented by a line on the base. -/
def higherProjectionIso :
    (R.tensor L).moduleSheaf ≅ higherDirectImage hp (K.tensor (L.pullback hp)).moduleSheaf q :=
  glueIso L.domain (fun x ↦ ⟨_,L.mem_domain x⟩) (K.projectionIsoOver hp L q φ)
    (fun _ _ _ hi hj s ↦ K.projectionIsoOver_agree hp L q φ hi hj s)

/-- In any local frame the comparison is induced by tensoring with
the pulled back frame before deriving. -/
theorem higherProjectionIso_apply (h : U ≤ L.domain i) (s : R.sectionsOn U) :
    (K.higherProjectionIso hp L q φ).hom.val.app (op U) (R.tensorFrameEquiv L h s) =
      equivOn (K.tensorImageFrameIso hp L q h) le_rfl (φ.hom.val.app (op U) s) :=
  (glueIso_hom_apply L.domain (fun x ↦ ⟨_,L.mem_domain x⟩) (K.projectionIsoOver hp L q φ)
    (fun _ _ _ hi hj t ↦ K.projectionIsoOver_agree hp L q φ hi hj t) i h
      (R.tensorFrameEquiv L h s)).trans (K.projectionIsoOver_apply hp L q φ h s)

end LineCocycle

end ComplexGeometry
