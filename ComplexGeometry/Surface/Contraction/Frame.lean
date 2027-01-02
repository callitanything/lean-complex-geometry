module

public import ComplexGeometry.Curve.Point.Kernel
public import ComplexGeometry.LineBundle.Tensor.FrameSections
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.LineBundle.Tensor.FrameIsoOver

/-!
# A local frame of the source of a contraction with arbitrary coefficients
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer Oka.Stein.Open OpenImage

namespace LineCocycle

variable {E ι κ : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} (K : LineCocycle E X κ)
  {U V : Opens X} {i : ι} (h : U ≤ L.domain i)

/-- Send a section of the target to the homomorphism taking
the chosen local frame to that section. -/
def homFrameEquiv : K.sectionsOn U ≃ₗ[HolomorphicFunction E U] (L.homLine K).sectionsOn U :=
  (K.tensorFrameEquiv (L.power (-1)) (i := i) h).trans
    (((K.restrict U).tensorComm ((L.power (-1)).restrict U)).sectionsEquiv)

theorem homFrameEquiv_apply (v : K.sectionsOn U) (x : U) :
    (homFrameEquiv K h v).val x = L.factor (L.indexAt x.val) i x.val * v.val x := by
  change (1 : ℂ) * (K.tensorFrameEquiv (L.power (-1)) (i := i) h v).val x = _
  erw [tensorFrameEquiv_apply, localFrame_apply]
  change (1 : ℂ) * (L.factor i (L.indexAt x.val) x.val ^ (-1 : ℤ) * v.val x) = _
  rw [one_mul, zpow_neg, zpow_one, L.factor_inv (h x.property) (L.mem_domain x.val)]

theorem homFrameEquiv_res (r : V ≤ U) (v : K.sectionsOn U) :
    (L.homLine K).restrictSections r (homFrameEquiv K h v) =
      homFrameEquiv K (r.trans h) (K.restrictSections r v) := by
  apply Subtype.ext
  rfl

theorem contractSection_homFrameEquiv (s : L.sections) (v : K.sectionsOn U) :
    (contractSection s K).mapOn U (homFrameEquiv K h v) =
      L.localCoeffEquiv h (L.toOpen U s) • v := by
  apply Subtype.ext
  funext x
  change _ = L.localCoeffEquiv h (L.toOpen U s) x * v.val x
  rw [Hom.mapOn_apply, contractSection_apply, homFrameEquiv_apply, localCoeffEquiv_toOpen, coeff]
  ring

end LineCocycle

end ComplexGeometry
