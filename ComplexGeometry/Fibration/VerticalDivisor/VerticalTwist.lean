module

public import ComplexGeometry.LineBundle.Tensor.Tube
public import ComplexGeometry.Fibration.VerticalDivisor.VerticalDirectImage

/-!
# A direct image of a vertical section with a base twist

Tensor the comparison on tubes with a line from the base. A vertical
order and an effective divisor suffice for this single power.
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
  {ν : Type*} (A : LineCocycle ℂ B ν)

def verticalTwistMap :
    ((A.tensor (CurveDivisor.line D)).pullback hp).Hom ((A.pullback hp).tensor L) :=
  (verticalMap hp ho hD h).tensorLeft (A.pullback hp)

include e hs hpr hconn in
theorem bijective_verticalTwistMap_on (U : Opens B) :
    Bijective ((verticalTwistMap hp ho hD h A).mapOn (fiberTube hp.continuous U)) := by
  have ha := bijective_mapOn_of_vertical_order e hp ho hs hpr hconn hD h
    (verticalMap_spec hp ho hD h)
  exact (verticalMap hp ho hD h).bijective_mapOn_tensorLeft_pullback hp A ha U

/-- Direct image over the base, respecting multiplication by base functions. -/
def verticalTwistDirectImageIso :
    (A.tensor (CurveDivisor.line D)).moduleSheaf ≅
      (holomorphicPushforward hp).obj ((A.pullback hp).tensor L).moduleSheaf :=
  (A.tensor (CurveDivisor.line D)).curvePullbackDirectImageIso e hp ho hs hpr hconn ≪≫
    (verticalTwistMap hp ho hD h A).pushforwardIso hp
      (bijective_verticalTwistMap_on e hp ho hs hpr hconn hD h A)

theorem verticalTwistDirectImageIso_hom_app (U : Opens B)
    (f : (A.tensor (CurveDivisor.line D)).sectionsOn U) :
    (show ((A.pullback hp).tensor L).sectionsOn (fiberTube hp.continuous U) from
      (verticalTwistDirectImageIso e hp ho hs hpr hconn hD h A).hom.val.app (op U) f) =
      (verticalTwistMap hp ho hD h A).mapOn (fiberTube hp.continuous U)
        ((A.tensor (CurveDivisor.line D)).pullbackOn hp U f) := by
  change ((verticalTwistMap hp ho hD h A).pushforwardIso hp _).hom.val.app (op U)
    (((A.tensor (CurveDivisor.line D)).curvePullbackDirectImageIso e hp ho hs hpr hconn).hom.val.app (op U) f) = _
  rw [curvePullbackDirectImageIso_hom_app]
  exact Hom.pushforwardIso_hom_app hp (verticalTwistMap hp ho hD h A) _ U _

end ComplexGeometry.LineCocycle
