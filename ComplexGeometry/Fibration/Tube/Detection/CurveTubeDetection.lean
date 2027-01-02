module

import ComplexGeometry.Fibration.Tube.Detection.SmallTubeRestriction
import ComplexGeometry.Fibration.Tube.Detection.ConnectedTubeDetection
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantChangeInjection
public import ComplexGeometry.Sheaf.Period.Integral.IntegralFirstSections
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Detection at all values of a proper map to a curve
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)

variable [ConnectedSpace M] [SecondCountableTopology M] [Nontrivial B]
  (hc : ∀ y, (∀ x, p x = y → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {y}))

include hpr hs hc

variable {U : Opens B} [PreconnectedSpace U] (a : U)

theorem injective_constantValue_curve {P : Type} [AddCommGroup P]
    (J : InjectiveResolution (GX (TopCat.of M) P)) (k : P →ₗ[ℤ] ℚ) (hk : Injective k) :
    Injective (constantValue (⟨p, hp.continuous⟩ : C(M, B)) J hpr a.val a.property) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  apply injective_constantValue_of_tubes (⟨p, hp.continuous⟩ : C(M, B)) J hpr
  · intro x W hx
    obtain ⟨V, hv, hsub, he, hdetect⟩ :=
      exists_disc_injective_pullConstant_tube hp hpr hs hc x.val (W.isOpen.mem_nhds hx)
    refine ⟨V, hv, hsub, ?_⟩
    intro b
    exact injective_pullConstant_of_coeff k hk
      (TopCat.ofHom (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) b)) (hdetect b)

theorem injective_integralFirstValue_curve :
    Injective (integralFirstValue (⟨p, hp.continuous⟩ : C(M, B)) hpr a.val a.property) := by
  exact injective_constantValue_curve hp hpr hs hc a
    (injectiveResolution (GX (TopCat.of M) ℤ))
    (Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap Int.cast_injective

theorem injective_rationalFirstValue_curve :
    Injective (constantValue (⟨p, hp.continuous⟩ : C(M, B)) (injectiveResolution (GX (TopCat.of M) ℚ))
      hpr a.val a.property) := by
  exact injective_constantValue_curve hp hpr hs hc a
    (injectiveResolution (GX (TopCat.of M) ℚ)) (LinearMap.id) Function.injective_id

end ComplexGeometry
