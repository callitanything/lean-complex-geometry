module

import ComplexGeometry.Fibration.Plane.PuncturePaths
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Fibration.Parallel.RegularRationalSections
import ComplexGeometry.Curve.Sphere.Basic
import ComplexGeometry.Fibration.LocalProduct.RegularProducts
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Detection of a rational section on any single regular fiber
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {S : Set RiemannSphere} (hs : S.Finite)
  (hd : ∀ x, p x ∉ S → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hsurj : Surjective p)

include hd hsurj

omit [ConnectedSpace X] in
/-- The fiber value of a rational section detects its vanishing even when
the complement of the regular open set is empty. -/
theorem injective_rationalValue_sphere (a : RiemannSphere) (ha : a ∉ S) :
    letI := FiniteDimensional.proper ℂ E
    letI := ChartedSpace.secondCountable_of_sigmaCompact E X
    Injective (fun γ : rationalFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere))
      (⟨Sᶜ, hs.isClosed.isOpen_compl⟩ : Opens RiemannSphere) ↦
      (rationalValues hp (⟨Sᶜ, hs.isClosed.isOpen_compl⟩ : Opens RiemannSphere) γ).val ⟨a, ha⟩) := by
  let := FiniteDimensional.proper ℂ E
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  let : SecondCountableTopology RiemannSphere :=
    ChartedSpace.secondCountable_of_sigmaCompact ℂ RiemannSphere
  let U : Opens RiemannSphere := ⟨Sᶜ, hs.isClosed.isOpen_compl⟩
  let : SecondCountableTopology U := inferInstance
  have hdis : IsDiscrete (U : Set RiemannSphere)ᶜ := by
    change IsDiscrete (Sᶜ)ᶜ
    simpa using hs.isDiscrete
  let : PathConnectedSpace U := pathConnectedSpace_open_of_discrete_compl hdis ⟨a, ha⟩
  have hd' : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := hd
  intro s t hst
  apply (bijective_rationalValues hp hp.continuous.isProperMap hsurj hd').injective
  apply (hasLocalProducts_tube hp hp.continuous.isProperMap hsurj hd').injective_evaluateFiber ⟨a, ha⟩ 1
  exact hst

end ComplexGeometry
