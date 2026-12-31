module

public import ComplexGeometry.Fibration.Tube.Section.VerticalTubeMap
public import ComplexGeometry.LineBundle.Projection.PushforwardComparison
public import ComplexGeometry.Fibration.DirectImage.CurveDirectImage
public import ComplexGeometry.Fibration.VerticalDivisor.WholeFiberOrder

/-!
# Direct image of a vertical divisor

The isomorphism of modules over the structure sheaf carries the
distinguished section of the divisor line to the given section upstairs.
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
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {t : HolomorphicFunction ℂ B} {b : B}
  [SecondCountableTopology M] (ho : IsOpenMap p) (hs : Surjective p)
  (hpr : IsProperMap p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))
  [T1Space B] {D : Function.locallyFinsupp B ℤ} (hD : 0 ≤ D)
  (h : ∀ b, HasVerticalOrderAt hp u b (D b).toNat)

/-- Multiplication by the quotient of the two distinguished sections. -/
def verticalMap : ((CurveDivisor.line D).pullback hp).Hom L :=
  (dividesSection_of_vertical_order hD h ho).choose

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [SecondCountableTopology M] in
theorem verticalMap_spec :
    (verticalMap hp ho hD h).mapSections ((CurveDivisor.line D).pullbackSections hp (CurveDivisor.canonicalSection D hD)) = u := by
  exact (dividesSection_of_vertical_order hD h ho).choose_spec

/-- Direct image with the prescribed effective divisor on the base. -/
def verticalDirectImageIso :
    (CurveDivisor.line D).moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf :=
  (CurveDivisor.line D).curvePullbackDirectImageIso e hp ho hs hpr hconn ≪≫
    (verticalMap hp ho hD h).pushforwardIso hp (by
      intro U
      exact bijective_mapOn_of_vertical_order e hp ho hs hpr hconn hD h (verticalMap_spec hp ho hD h) U
    )

theorem verticalDirectImageIso_hom_app (U : Opens B) (f : (CurveDivisor.line D).sectionsOn U) :
    (show L.sectionsOn (fiberTube hp.continuous U) from
      (verticalDirectImageIso e hp ho hs hpr hconn hD h).hom.val.app (op U) f) =
      (verticalMap hp ho hD h).mapOn (fiberTube hp.continuous U)
        ((CurveDivisor.line D).pullbackOn hp U f) := by
  change ((verticalMap hp ho hD h).pushforwardIso hp _).hom.val.app (op U)
    (((CurveDivisor.line D).curvePullbackDirectImageIso e hp ho hs hpr hconn).hom.val.app (op U) f) = _
  rw [curvePullbackDirectImageIso_hom_app]
  exact Hom.pushforwardIso_hom_app hp (verticalMap hp ho hD h) _ U _

theorem verticalDirectImageIso_hom_canonicalSection (U : Opens B) :
    (show L.sectionsOn (fiberTube hp.continuous U) from
      (verticalDirectImageIso e hp ho hs hpr hconn hD h).hom.val.app (op U)
        ((CurveDivisor.line D).toOpen U (CurveDivisor.canonicalSection D hD))) =
      L.toOpen (fiberTube hp.continuous U) u := by
  rw [verticalDirectImageIso_hom_app]
  apply Subtype.ext
  funext x
  have hh := congrFun (congrArg Subtype.val (verticalMap_spec hp ho hD h)) x.val
  exact hh

end ComplexGeometry.LineCocycle
