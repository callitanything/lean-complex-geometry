module

import ComplexGeometry.Surface.Intersection.Euler.EulerGerm
import ComplexGeometry.Topology.Orientation.Product.RetractCup
import ComplexGeometry.Manifold.Topology.SmoothRetraction
import ComplexGeometry.Manifold.Immersion.RetractionGerm
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.LineBundle.Euler.LineEulerClass
public import ComplexGeometry.Manifold.Topology.ComplexDuality
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass

/-!
# Evaluation on a curve by cupping with the Euler class of its divisor bundle
-/

public section

open CategoryTheory TauCeti Set Function Module Filter
open scoped Manifold ContDiff MonoidalCategory TensorProduct Topology TauCeti.ComplexManifold

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace ComplexGeometry.LineCocycle.IsDefiningSection

open Singular Singular.Supported

variable {E X B : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [TopologicalSpace B] [T2Space B] [CompactSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {M : ModuleCat.{0} ℤ}
  (μ : M ⊗ integerCoefficients.{0} ⟶ M) (hμ : ∀ x : M, μ (x ⊗ₜ (1 : ULift.{0} ℤ)) = x)
  {U : Set X} {f : C(B,X)} {L : LineCocycle E X ι} {s : L.sections}
  (hs : IsDefiningSection s (range f))
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] [ConnectedSpace B]
  (hd : finrank ℂ E = 2) (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ f) (he : Topology.IsEmbedding f)
  (hi : ∀ b, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) f b))

include hs hf he hi hμ in
/-- A transverse holomorphic section cutting out a compact connected embedded curve
represents evaluation on that curve, with arbitrary abelian coefficients. -/
theorem eval_cup_eulerClass
    (a : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ M 2) :
    (complexFundamentalOrientation X (r := 1) hd).evalFundamentalClass
      (real_dimension_of_complex (r := 1) hd) M (ContinuousMap.id X)
      ((TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv μ 2 2 4 rfl
        a L.eulerClass) =
    (complexHomologicalOrientation B).evalFundamentalClass Complex.finrank_real_complex
      M (ContinuousMap.id B) (TopCat.singularCohomologyMap (TopCat.ofHom f) 2 a) := by
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  obtain ⟨U,hU,hu,r,hr,hiso⟩ := exists_retraction_cohomology f hf he hi
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  obtain ⟨r',hr',g,-,hg,hgf,heq⟩ :=
    exists_retraction_holomorphic_near f hf he hU hu r hr b (hi b)
  rw [← hs.forget_relativeEuler]
  exact eval_cup_of_retraction μ (show 2 + 2 = 4 from rfl)
    (complexFundamentalOrientation X (r := 1) hd) (real_dimension_of_complex (r := 1) hd)
    (complexHomologicalOrientation B) Complex.finrank_real_complex
    f hU hu r' hr' (hiso M 2).1 hs.relativeEuler b
    (hs.localEval_retraction μ hμ hu r' hr' hd hU (hf b) hg hgf heq) a

end ComplexGeometry.LineCocycle.IsDefiningSection
