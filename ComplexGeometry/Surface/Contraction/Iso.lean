module

public import ComplexGeometry.Surface.Contraction.Frame
public import ComplexGeometry.Sheaf.InverseImage.Germ.IsoOver
public import ComplexGeometry.Sheaf.Module.Scalar.LocalScalarStalk
import ComplexGeometry.Sheaf.Module.Scalar.LocalMapExt

/-!
# Local multiplication on a line bundle in the frame dual to a defining equation
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality OpenImage

namespace LineCocycle

variable {E ι κ : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} (K : LineCocycle E X κ)
  {U V : Opens X} {i : ι} (h : U ≤ L.domain i)

local notation "res" => Oka.Stein.Open.restrict

def homFrameIsoOver : res U K.moduleSheaf ≅ res U (L.homLine K).moduleSheaf :=
  isoOver (fun _ k ↦ homFrameEquiv K (k.trans h))
    (fun _ _ k r v ↦ homFrameEquiv_res K (k.trans h) r v)

theorem equivOn_homFrameIsoOver (r : V ≤ U) (v : K.sectionsOn V) :
    equivOn (homFrameIsoOver K h) r v = homFrameEquiv K (r.trans h) v :=
  equivOn_isoOver (L := K.moduleSheaf) (M := (L.homLine K).moduleSheaf)
    (fun _ k ↦ homFrameEquiv K (k.trans h))
    (fun _ _ k l s ↦ homFrameEquiv_res K (k.trans h) l s) r v

theorem homFrameIsoOver_equation (s : L.sections) :
    (homFrameIsoOver K h).hom ≫ (resF U _).map (contractSection s K).moduleMap =
      (localScalar (E := E) (U := U) (L.localCoeffEquiv h (L.toOpen U s))).app
        (res U K.moduleSheaf) := by
  apply ext_onSections
  intro V r v
  erw [onSections_comp, onSections_global, localScalar, onSections_scalar]
  have he := equivOn_homFrameIsoOver K h r v
  change (contractSection s K).mapOn V (equivOn (homFrameIsoOver K h) r v) =
    (L.localCoeffEquiv (r.trans h) (L.toOpen V s)) • (show K.sectionsOn V from v)
  erw [he, contractSection_homFrameEquiv]

end LineCocycle

end ComplexGeometry
