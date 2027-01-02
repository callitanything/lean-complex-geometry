module

import ComplexGeometry.Manifold.Topology.RealEmbedding
public import ComplexGeometry.Topology.Cohomology.Linear.RetractClass
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# A neighborhood of a complex submanifold retracting to its parametrization
-/

public section

open TauCeti Function CategoryTheory Set TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexGeometry

open Singular Singular.Supported

variable {X B E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ,F) ∞ B] [Nonempty B]

theorem exists_retraction_cohomology [SecondCountableTopology X] (f : C(B,X))
    (hf : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ f) (he : Topology.IsEmbedding f)
    (hd : ∀ b, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) f b)) :
    ∃ U : Set X, IsOpen U ∧ ∃ hs : range f ⊆ U, ∃ r : C(U,B),
      LeftInverse r (intoSubset f hs) ∧
      ∀ (M : ModuleCat.{0} ℤ) (p : ℕ),
        Bijective (TopCat.singularCohomologyMap (R := integerCoefficients.{0})
          (k := ℤ) (M := M) (TopCat.ofHom (intoSubset f hs)) p) := by
  let := FiniteDimensional.trans ℝ ℂ E
  let := FiniteDimensional.trans ℝ ℂ F
  let := IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ,E) ∞ X)
  let := IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ,F) ∞ B)
  let i := SmoothEmbedding.ofIsSmoothEmbedding f (isSmoothEmbedding_real hf he hd)
  obtain ⟨W,hW,hi,-,r,hr,hri⟩ := i.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  obtain ⟨U,hU,hUW,e,he'⟩ := i.exists_homotopyEquiv_subset hW hi
  simp only [i, SmoothEmbedding.ofIsSmoothEmbedding_apply] at he' hri
  have hs : range f ⊆ U := by
    rintro _ ⟨y,rfl⟩
    exact (show (e y).val = f y from he' y) ▸ (e y).property
  let r' : C(U,B) := ⟨fun x ↦ r x.val, (hr.continuousOn.mono hUW).domRestrict⟩
  refine ⟨U,hU,hs,r',hri,fun M p ↦ ?_⟩
  have eq : intoSubset f hs = e.toFun :=
    ContinuousMap.ext fun y ↦ Subtype.ext (he' y).symm
  rw [eq]
  have := e.isIso_singularCohomologyMap integerCoefficients.{0} ℤ M p
  exact ConcreteCategory.bijective_of_isIso _

end ComplexGeometry
