module

import ComplexGeometry.Fibration.Period.Frame.ConstantPropagation
import ComplexGeometry.Fibration.Parallel.RegularRationalSections
import ComplexGeometry.Fibration.Plane.PuncturePaths
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Fibration.Tube.Comparison.ProperFiber
import ComplexGeometry.Curve.Sphere.Basic
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Propagation across the critical values on the sphere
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

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)

variable {P : Type} [AddCommGroup P] (J : InjectiveResolution (GX (TopCat.of X) P))

include hsurj

omit [ConnectedSpace X] in
theorem constantValue_ne_zero_of_regular_sphere
    (s : S (constantImage (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) P 1).obj ⊤)
    (h : ∃ b : RiemannSphere, (∀ y, p y = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p y)) ∧
      constantValue (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) J hp.continuous.isProperMap b
        (U := ⊤) trivial s ≠ 0) (a : RiemannSphere) :
    constantValue (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) J hp.continuous.isProperMap a
      (U := ⊤) trivial s ≠ 0 := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact E X
  let : StronglyLocallyContractibleSpace X := stronglyLocallyContractible_of_real_model E X
  let : SecondCountableTopology RiemannSphere := ChartedSpace.secondCountable_of_sigmaCompact ℂ RiemannSphere
  let K : Set RiemannSphere := p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)}
  have hK : IsClosed K ∧ IsDiscrete K := closed_discrete_criticalValues_curve hp hp.continuous.isProperMap.isClosedMap
  let U : Opens RiemannSphere := ⟨Kᶜ, hK.1.isOpen_compl⟩
  have hd (x : X) (hx : p x ∈ U) : Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := by
    by_contra hn
    exact hx ⟨x, hn, rfl⟩
  have hU : Dense (U : Set RiemannSphere) := by
    apply (dense_regularValues_curve_of_isClosedMap hp hp.continuous.isProperMap.isClosedMap).mono
    intro b hb ⟨x, hx, hxb⟩
    exact hx (hb x hxb)
  obtain ⟨b, hb, hn⟩ := h
  have hbU : b ∈ U := by
    intro hbK
    obtain ⟨x, hx, hxb⟩ := hbK
    exact hx (hb x hxb)
  let : PathConnectedSpace U := pathConnectedSpace_open_of_discrete_compl
    (by simpa [U] using hK.2) ⟨b, hbU⟩
  have hprod := hasProductBasis_regularValues hp hp.continuous.isProperMap hsurj hd
  exact constantValue_ne_zero (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) J
    hp.continuous.isProperMap hprod hU s ⟨⟨b, hbU⟩, hn⟩ a

end ComplexGeometry
