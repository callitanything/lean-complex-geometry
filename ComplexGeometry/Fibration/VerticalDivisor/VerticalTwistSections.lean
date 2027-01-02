module

public import ComplexGeometry.Fibration.VerticalDivisor.VerticalTwist
import ComplexGeometry.Curve.LinearSeries.Pullback
import ComplexGeometry.LineBundle.Tensor.Tube
import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorPullbackFrame

/-!
# Sections of a vertical line with a twist from the base

The comparison is linear over the complex numbers. Its normalization
is given by the image of products with the divisor section.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {t : HolomorphicFunction ℂ B} {b : B}
  (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  [T1Space B] {D : Function.locallyFinsupp B ℤ} (hD : 0 ≤ D)
  (h : ∀ b, HasVerticalOrderAt hp u b (D b).toNat)
  {ν : Type*} (A : LineCocycle ℂ B ν)

def verticalTwistEquiv :
    (A.tensor (CurveDivisor.line D)).sections ≃ₗ[ℂ] ((A.pullback hp).tensor L).sections :=
  LinearEquiv.ofBijective
    (((verticalTwistMap hp ho hD h A).mapSections.restrictScalars ℂ).comp
      ((A.tensor (CurveDivisor.line D)).pullbackSections hp)) (by
      have hbase := (A.tensor (CurveDivisor.line D)).bijective_pullbackSections_curve
        hp ho hs hpr hconn
      have hmap := (verticalTwistMap hp ho hD h A).bijective_mapSections_of_tubes hp
        (bijective_verticalTwistMap_on hp ho hs hpr hconn hD h A)
      exact hmap.comp hbase
    )

theorem verticalTwistEquiv_tensor_canonicalSection (f : A.sections) :
    verticalTwistEquiv hp ho hs hpr hconn hD h A
      (A.tensorSections _ f (CurveDivisor.canonicalSection D hD)) =
      (A.pullback hp).tensorSections L (A.pullbackSections hp f) u := by
  apply Subtype.ext
  funext x
  have hh := congrFun (congrArg Subtype.val (verticalMap_spec hp ho hD h)) x
  change (verticalMap hp ho hD h).val x * (CurveDivisor.canonicalSection D hD).val (p x) = u.val x at hh
  change (verticalMap hp ho hD h).val x * (f.val (p x) * (CurveDivisor.canonicalSection D hD).val (p x)) =
    f.val (p x) * u.val x
  rw [← hh]
  ring

theorem verticalTwistEquiv_apply (f : (A.tensor (CurveDivisor.line D)).sections)
    {x : M} (hx : D (p x) = 0) :
    (verticalTwistEquiv hp ho hs hpr hconn hD h A f).val x = f.val (p x) * u.val x := by
  have hh := congrFun (congrArg Subtype.val (verticalMap_spec hp ho hD h)) x
  change (verticalMap hp ho hD h).val x * (CurveDivisor.canonicalSection D hD).val (p x) = u.val x at hh
  simp only [CurveDivisor.canonicalSection_apply, hx, ↓reduceIte, mul_one] at hh
  change (verticalMap hp ho hD h).val x * f.val (p x) = f.val (p x) * u.val x
  rw [hh]
  ring

include ho hs hpr hconn hD h in
theorem finrank_vertical_twist :
    Module.finrank ℂ ((A.pullback hp).tensor L).sections =
      Module.finrank ℂ (A.tensor (CurveDivisor.line D)).sections := by
  exact (verticalTwistEquiv hp ho hs hpr hconn hD h A).finrank_eq.symm

end ComplexGeometry.LineCocycle
