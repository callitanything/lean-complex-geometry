module

public import ComplexGeometry.LineBundle.Frame.LocalFrame
public import ComplexGeometry.LineBundle.Tensor.Iso
public import ComplexGeometry.LineBundle.Section.Trivial

/-!
# Tensoring sections with a chosen local frame
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E ι κ : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (K : LineCocycle E X κ) (L : LineCocycle E X ι)
  {U V : Opens X} {i j : ι}

/-- The coefficient of frame i in frame j as a holomorphic function. -/
def frameFactor (hi : U ≤ L.domain i) (hj : U ≤ L.domain j) : HolomorphicFunction E U :=
  L.localCoeffEquiv hj (L.localFrame hi)

theorem frameFactor_apply (hi : U ≤ L.domain i) (hj : U ≤ L.domain j) (x : U) :
    L.frameFactor hi hj x = L.factor i j x.val := by
  rw [frameFactor,localCoeffEquiv_apply,localFrame_apply]
  simpa only [mul_comm] using
    (L.comp i (L.indexAt x.val) j x.val (hi x.property) (L.mem_domain x.val) (hj x.property)).symm

/-- Tensoring a section with a local frame. -/
def tensorFrameEquiv (h : U ≤ L.domain i) :
    K.sectionsOn U ≃ₗ[HolomorphicFunction E U] (K.tensor L).sectionsOn U :=
  let e : (trivial E U).Iso (L.restrict U) :=
    ⟨(L.restrict U).sectionsEquivHom (L.localFrame h),L.localFrame_ne_zero h⟩
  ((K.restrict U).tensorTrivial.symm.trans ((Iso.refl (K.restrict U)).tensor e)).sectionsEquiv

theorem tensorFrameEquiv_apply (h : U ≤ L.domain i) (s : K.sectionsOn U) (x : U) :
    (K.tensorFrameEquiv L h s).val x = (L.localFrame h).val x * s.val x := by
  change (1 * (L.localFrame h).val x * (1 : ℂ)⁻¹) * s.val x = _
  simp

theorem tensorFrameEquiv_res (h : U ≤ L.domain i) (r : V ≤ U) (s : K.sectionsOn U) :
    (K.tensor L).restrictSections r (K.tensorFrameEquiv L h s) =
      K.tensorFrameEquiv L (r.trans h) (K.restrictSections r s) := by
  apply Subtype.ext
  rfl

theorem tensorFrameEquiv_change (hi : U ≤ L.domain i) (hj : U ≤ L.domain j)
    (s : K.sectionsOn U) :
    K.tensorFrameEquiv L hi s = L.frameFactor hi hj • K.tensorFrameEquiv L hj s := by
  apply Subtype.ext
  funext x
  change (K.tensorFrameEquiv L hi s).val x =
    L.frameFactor hi hj x * (K.tensorFrameEquiv L hj s).val x
  rw [tensorFrameEquiv_apply, tensorFrameEquiv_apply, frameFactor_apply,
    L.localFrame_change hi hj, mul_assoc]

end LineCocycle

end ComplexGeometry
