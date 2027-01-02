module

public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Fibration.RegularValue.RegularValues
import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection

/-!
# Compatibility of regular fibers with restriction to the base

Computing on the submersion over the open of regular values gives
the same canonical orders as forming the original level sets.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F D E : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

variable {M B : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]

variable (e : E ≃ₗ[ℂ] F × D) {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  {U : Opens B} (c : U)
  (hy : ∀ x, p x = c.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

/-- The fiber inside a tube over an open neighborhood. -/
def tubeFiberAtlas : EmbeddedAtlas F E (tubeProjection hp.continuous U ⁻¹' {c}) :=
  regularFiberAtlas e (contMDiff_tubeProjection hp U) c
    (fun y h ↦ surjective_mfderiv_tubeProjection hp y (hy y.val (congrArg Subtype.val h)))

/-- The tautological identification over the ambient manifold. -/
def regularFiberOpenEquiv :
    letI := (regularFiberAtlas e hp c.val hy).chartedSpace
    letI := (tubeFiberAtlas e hp c hy).chartedSpace
    ↥(p ⁻¹' {c.val}) ≃ₘ⟮𝓘(ℂ, F), 𝓘(ℂ, F)⟯ ↥(tubeProjection hp.continuous U ⁻¹' {c}) := by
  let A := regularFiberAtlas e hp c.val hy
  let C := tubeFiberAtlas e hp c hy
  let f : ↥(p ⁻¹' {c.val}) ≃ ↥(tubeProjection hp.continuous U ⁻¹' {c}) :=
    { toFun := fun x ↦ ⟨fiberToTube hp c x, tubeProjection_fiberToTube hp c x⟩
      invFun := fun y ↦ ⟨y.val.val, congrArg Subtype.val y.property⟩
      left_inv := fun x ↦ Subtype.ext rfl
      right_inv := fun y ↦ Subtype.ext (Subtype.ext rfl) }
  refine @Diffeomorph.mk ℂ _ F _ _ F _ _ F _ F _ 𝓘(ℂ, F) 𝓘(ℂ, F)
    _ _ A.chartedSpace _ _ C.chartedSpace ∞ f ?_ ?_
  · let := A.chartedSpace
    exact C.contMDiff_iff.mpr (contMDiff_fiberToTube hp c A.contMDiff_val)
  · let := C.chartedSpace
    exact A.contMDiff_iff.mpr (contMDiff_subtypeVal.comp C.contMDiff_val)

theorem regularFiberOpenEquiv_val (x : ↥(p ⁻¹' {c.val})) :
    (regularFiberOpenEquiv e hp c hy x).val.val = x.val := by
  rfl

theorem regularFiberOpen_order :
    (tubeFiberAtlas e hp c hy).order = (regularFiberAtlas e hp c.val hy).order := by
  let A := regularFiberAtlas e hp c.val hy
  let C := tubeFiberAtlas e hp c hy
  let := A.chartedSpace
  let := A.isManifold
  let := C.chartedSpace
  let := C.isManifold
  let f := regularFiberOpenEquiv e hp c hy
  apply Nat.dvd_antisymm
  · exact canonicalOrder_dvd_of_localDiffeomorph f.symm.isLocalDiffeomorph
  · exact canonicalOrder_dvd_of_localDiffeomorph f.isLocalDiffeomorph

theorem fiberOrder_regularProjection (hpr : IsProperMap p) (b : regularValueOpen e hp hpr) :
    fiberOrder e (contMDiff_tubeProjection hp (regularValueOpen e hp hpr))
      (surjective_mfderiv_regularProjection e hp hpr) b =
    (regularFiberAtlas e hp b.val ((mem_regularValueOpen e hp hpr b.val).mp b.property)).order := by
  exact regularFiberOpen_order e hp b _

end ComplexGeometry
