/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/DeRham/Harmonic/Projection.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Regularity

/-!
# The harmonic projection on a compact Riemannian manifold

Let `M` be a compact oriented Riemannian manifold without boundary, modelled on `ℝⁿ`, of dimension
`m = k + 2 + l`, so that `k + 1` is an intermediate degree. By Weyl's lemma
(`TauCeti.L2Form.mem_harmonicSpace_iff_exists_mem_harmonicForms`), the `L²` harmonic space
`ℋᵏ⁺¹` of weakly closed and weakly coclosed square-integrable forms consists of the classes of the
smooth harmonic forms; this file records it as a linear equivalence
(`TauCeti.harmonicFormsEquivHarmonicSpace`). The harmonic space is closed, so it has an orthogonal
projection, and pulling it back to smooth forms gives the **harmonic projection**
`H : Ωᵏ⁺¹(M) → ℋᵏ⁺¹(M)` (`TauCeti.harmonicProjection`): `H φ` is the unique harmonic form with
`φ - H φ` orthogonal to all harmonic forms for the pairing `∫_M ⟨α, β⟩ dvol`
(`TauCeti.harmonicProjection_eq_iff`).

The harmonic projection is the identity on harmonic forms, symmetric for the pairing, and kills
the exact and the coexact forms (`TauCeti.harmonicProjection_mextDerivₗ`,
`TauCeti.harmonicProjection_codifferential`); in particular cohomologous closed forms have the same
harmonic projection. By the Hodge–Kodaira decomposition of `L²` forms, the
remainder `φ - H φ` of a smooth form lies in the `L²` closure of the exact plus coexact forms, and
in the closure of the exact forms when `φ` is closed
(`TauCeti.toL2Form_sub_harmonicProjection_mem_topologicalClosure_range_mextDerivₗ`). That a
closed form is in fact its harmonic projection plus an exact form, the remaining analytic content
of the Hodge theorem in these degrees, is proved through the Poisson equation `Δβ = φ - H φ` in
`TauCeti.Geometry.Manifold.DeRham.Harmonic.HodgeTheorem`.

## Main definitions

* `TauCeti.harmonicFormsEquivHarmonicSpace`: the smooth harmonic forms are the `L²` harmonic
  space.
* `TauCeti.harmonicProjection`: the harmonic projection of smooth forms.

## Main results

* `TauCeti.toL2Form_harmonicProjection`: the harmonic projection is the orthogonal projection onto
  the `L²` harmonic space.
* `TauCeti.harmonicProjection_coe`: it is the identity on harmonic forms.
* `TauCeti.integral_alternatingFormInner_sub_harmonicProjection_eq_zero`,
  `TauCeti.harmonicProjection_eq_iff`: `H φ` is the harmonic form with `φ - H φ` orthogonal to the
  harmonic forms.
* `TauCeti.harmonicProjection_eq_harmonicProjection_iff`: two forms have the same harmonic
  projection exactly when they have the same pairing with every harmonic form.
* `TauCeti.integral_alternatingFormInner_harmonicProjection_left_eq_right`: it is symmetric.
* `TauCeti.harmonicProjection_mextDerivₗ`, `TauCeti.harmonicProjection_codifferential`,
  `TauCeti.harmonicProjection_hodgeLaplacian`: it kills exact and coexact forms, and so the image
  of the Hodge Laplacian.
* `TauCeti.toL2Form_sub_harmonicProjection_mem_sup`,
  `TauCeti.toL2Form_sub_harmonicProjection_mem_topologicalClosure_range_mextDerivₗ`: the
  remainder `φ - H φ` is a limit of exact plus coexact forms, of exact forms if `φ` is closed.
* `TauCeti.toL2Form_mem_orthogonal_ker_weakCodifferential_of_mem_exactForms`: in every degree, the
  `L²` class of an exact form is orthogonal to the weakly coclosed forms.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.8–6.11.
* K. Kodaira, *Harmonic fields in Riemannian manifolds (generalized potential theory)*, Ann. of
  Math. 50 (1949), 587–665.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M] [CompactSpace M]
  {m k l l' : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (hkl : k + 1 + 1 + l = m) (hkl' : k + 1 + l' = m)

/-- The Riemannian volume and the `L²` metric need only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceHarmonicProjection :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

open compactlySupportedForms

/-! ### Smooth harmonic forms and the `L²` harmonic space -/

/-- **The `L²` harmonic space consists of the smooth harmonic forms.** On a compact oriented
Riemannian manifold without boundary, taking `L²` classes is a linear equivalence from the
harmonic `(k + 1)`-forms onto the space of weakly closed and weakly coclosed `L²` forms. -/
def harmonicFormsEquivHarmonicSpace :
    harmonicForms o hkl' ≃ₗ[ℝ] L2Form.harmonicSpace o hkl :=
  LinearEquiv.ofBijective
    ((toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1) ∘ₗ
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)).toLinearMap ∘ₗ
          (harmonicForms o hkl').subtype).codRestrict _
      fun α ↦ (L2Form.toL2Form_mem_harmonicSpace_iff_mem_harmonicForms o hkl hkl'
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) α)).2 (by simp))
    ⟨fun _ _ h ↦ Subtype.ext <| (ofCompactSpace _ M _).injective <|
        toL2Form_injective (congrArg Subtype.val h),
      fun u ↦ by
        obtain ⟨α, hα, hαu⟩ :=
          (L2Form.mem_harmonicSpace_iff_exists_mem_harmonicForms o hkl hkl').1 u.property
        exact ⟨⟨α, hα⟩, Subtype.ext <|
          (LinearMap.codRestrict_apply _ _ _).trans (by simpa using hαu)⟩⟩

/-- The equivalence sends a harmonic form to its `L²` class. -/
@[simp]
theorem coe_harmonicFormsEquivHarmonicSpace_apply (α : harmonicForms o hkl') :
    (harmonicFormsEquivHarmonicSpace o hkl hkl' α : L2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)) =
      toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) α) :=
  (rfl)

/-! ### The harmonic projection of smooth forms -/

/-- **The harmonic projection** of smooth `(k + 1)`-forms on a compact oriented Riemannian manifold
without boundary: the harmonic form whose `L²` class is the orthogonal projection of the class of
`φ` onto the `L²` harmonic space. -/
def harmonicProjection :
    SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1) →ₗ[ℝ] harmonicForms o hkl' :=
  (harmonicFormsEquivHarmonicSpace o hkl hkl').symm.toLinearMap ∘ₗ
    (L2Form.harmonicSpace o hkl).orthogonalProjectionOnto.toLinearMap ∘ₗ
      toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1) ∘ₗ
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1)).toLinearMap

/-- The harmonic projection, read in the `L²` harmonic space, is the orthogonal projection of the
`L²` class. -/
theorem harmonicFormsEquivHarmonicSpace_harmonicProjection
    (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    harmonicFormsEquivHarmonicSpace o hkl hkl' (harmonicProjection o hkl hkl' φ) =
      (L2Form.harmonicSpace o hkl).orthogonalProjectionOnto
        (toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) φ)) := by
  simp [harmonicProjection]

/-- **The harmonic projection is the orthogonal projection onto the `L²` harmonic space**: the
`L²` class of `H φ` is the orthogonal projection of the class of `φ`. -/
theorem toL2Form_harmonicProjection (φ : SmoothForm 𝓘(ℝ, CoordinateSpace n) M ℝ (k + 1)) :
    toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
        (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) (harmonicProjection o hkl hkl' φ)) =
      (L2Form.harmonicSpace o hkl).starProjection
        (toL2Form 𝓘(ℝ, CoordinateSpace n) M (k + 1)
          (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) M (k + 1) φ)) := by
  rw [← coe_harmonicFormsEquivHarmonicSpace_apply o hkl hkl',
    harmonicFormsEquivHarmonicSpace_harmonicProjection, Submodule.starProjection_apply]

/-! ### The remainder `φ - H φ` -/

end TauCeti
