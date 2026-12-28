module

public import ComplexGeometry.Sheaf.Cohomology.CohomologyZero
public import ComplexGeometry.Sheaf.DirectImage.DirectImageEvaluation
public import ComplexGeometry.Sheaf.Coherent.FiniteCohomology

/-!
# Compatibility of the finite direct image theorem with global sections
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type} [TopologicalSpace N] [ChartedSpace F N] {p : M → N}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ p)
  [T2Space M] (hc : IsClosedMap p) (hf : ∀ y, Set.Finite (p ⁻¹' {y}))

theorem finiteDirectImageEquiv_zero
    (A : SheafOfModules.{0} (holomorphicStructureSheaf E M))
    (x : moduleCohomology A 0) :
    moduleCohomologyZero ((holomorphicPushforward hp).obj A)
        (finiteDirectImageEquiv hp hc hf A 0 x) =
      moduleCohomologyZero A x := by
  let := preservesFiniteColimits_pushforward (TopCat.ofHom ⟨p, hp.continuous⟩) hc hf
  exact exactDirectImageEquiv_zero (TopCat.ofHom ⟨p, hp.continuous⟩) (additiveSheaf A) x

end ComplexGeometry
