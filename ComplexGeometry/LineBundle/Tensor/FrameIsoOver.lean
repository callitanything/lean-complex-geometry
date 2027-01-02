module

public import ComplexGeometry.LineBundle.Tensor.FrameSections
public import ComplexGeometry.Sheaf.InverseImage.Germ.IsoOver
public import ComplexGeometry.Sheaf.Module.Scalar.LocalScalarStalk
public import ComplexGeometry.LineBundle.Sheaf.Basic
import ComplexGeometry.Sheaf.Module.Scalar.LocalMapExt

/-!
# The local tensor isomorphism and its transition on overlaps
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite

namespace LineCocycle

variable {E ι κ : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (K : LineCocycle E X κ) (L : LineCocycle E X ι)
  {U V : Opens X} {i j : ι}

open OpenImage HolomorphicModule
local notation "res" => Oka.Stein.Open.restrict

def tensorFrameIsoOver (h : U ≤ L.domain i) :
    res U K.moduleSheaf ≅ res U (K.tensor L).moduleSheaf :=
  isoOver (fun _ k ↦ K.tensorFrameEquiv L (k.trans h))
    (fun _ _ k r s ↦ K.tensorFrameEquiv_res L (k.trans h) r s)

theorem equivOn_tensorFrameIsoOver (h : U ≤ L.domain i) (r : V ≤ U) (s : K.sectionsOn V) :
    equivOn (K.tensorFrameIsoOver L h) r s = K.tensorFrameEquiv L (r.trans h) s :=
  equivOn_isoOver (L := K.moduleSheaf) (M := (K.tensor L).moduleSheaf)
    (fun _ k ↦ K.tensorFrameEquiv L (k.trans h))
    (fun _ _ k l t ↦ K.tensorFrameEquiv_res L (k.trans h) l t) r s

theorem tensorFrameIsoOver_restrictsTo (h : U ≤ L.domain i) (r : V ≤ U) :
    RestrictsTo (K.tensorFrameIsoOver L h).hom r (K.tensorFrameIsoOver L (r.trans h)).hom := by
  intro W j s
  exact (K.equivOn_tensorFrameIsoOver L h (j.trans r) s).trans
    (K.equivOn_tensorFrameIsoOver L (r.trans h) j s).symm

theorem tensorFrameIsoOver_change (hi : U ≤ L.domain i) (hj : U ≤ L.domain j) :
    (K.tensorFrameIsoOver L hi).hom = (K.tensorFrameIsoOver L hj).hom ≫
      (localScalar (L.frameFactor hi hj)).app (res U (K.tensor L).moduleSheaf) := by
  apply ext_onSections
  intro V r s
  erw [onSections_comp, localScalar, onSections_scalar]
  refine (K.equivOn_tensorFrameIsoOver L hi r s).trans ?_
  have he := K.equivOn_tensorFrameIsoOver L hj r s
  exact (K.tensorFrameEquiv_change L (r.trans hi) (r.trans hj) s).trans
    (congrArg (fun t : (K.tensor L).sectionsOn V ↦ L.frameFactor (r.trans hi) (r.trans hj) • t)
      he.symm)

end LineCocycle

end ComplexGeometry
