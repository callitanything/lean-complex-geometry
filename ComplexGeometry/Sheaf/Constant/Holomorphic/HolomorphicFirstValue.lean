module

public import ComplexGeometry.Sheaf.Cohomology.DegreeOne.ModuleFirstEdge
public import ComplexGeometry.Sheaf.DirectImage.Edge.FirstEdgeValue
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology

/-!
# Values of sections of the first higher direct image of holomorphic functions
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
  {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)

/-- The first higher direct image of the structure sheaf. -/
abbrev holomorphicFirstDirectImage :=
  higherDirectImage hf (SheafOfModules.unit (holomorphicStructureSheaf E M)) 1

/-- The degree-one edge map for holomorphic functions. -/
abbrev holomorphicFirstEdge :
    holomorphicCohomology E M 1 →ₗ[ℂ] moduleCohomology (holomorphicFirstDirectImage hf) 0 :=
  moduleFirstEdge hf _

variable
  {P : Type} {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace P] [ChartedSpace D P]
  {g : P → M} (hg : ContMDiff 𝓘(ℂ, D) 𝓘(ℂ, E) ∞ g)
  {b : N} (hb : ∀ z, f (g z) = b)

/-- Evaluation depends only on the germ near the image point. -/
def holomorphicFirstGerm :
    DirectImage.GermEvaluation (holomorphicFirstDirectImage hf) b (holomorphicCohomology D P 1) :=
  DirectImage.evaluation (holomorphicFunctionsMap hf).ringMap
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E M)))
    (TopCat.ofHom ⟨g, hg.continuous⟩) hb (holomorphicAdditiveMap hg)

/-- Value of a global section along a map into a fibre. -/
def holomorphicFirstValue :
    moduleCohomology (holomorphicFirstDirectImage hf) 0 →+ holomorphicCohomology D P 1 :=
  ((holomorphicFirstGerm hf hg hb).app (D := ⊤) trivial).comp
    (moduleCohomologyZero _).toAddMonoidHom

set_option backward.isDefEq.respectTransparency false in
theorem holomorphicFirstValue_edge (x : holomorphicCohomology E M 1) :
    holomorphicFirstValue hf hg hb (holomorphicFirstEdge hf x) =
      holomorphicCohomologyPullback hg 1 x := by
  change (holomorphicFirstGerm hf hg hb).app (D := ⊤) trivial
    ((moduleCohomologyZero _)
      ((moduleCohomologyZero _).symm
        (DirectImage.edge (holomorphicFunctionsMap hf).ringMap
          (injectiveResolution _) x))) = _
  rw [AddEquiv.apply_symm_apply]
  exact DirectImage.evaluation_edge (holomorphicFunctionsMap hf).ringMap
    (injectiveResolution _) (TopCat.ofHom ⟨g, hg.continuous⟩) hb (holomorphicAdditiveMap hg) x

theorem holomorphicFirstValue_eq_of_res_eq {V : Opens N} (hv : b ∈ V)
    {s t : moduleCohomology (holomorphicFirstDirectImage hf) 0}
    (h : Oka.Transfer.rst _ (show V ≤ ⊤ from le_top) (moduleCohomologyZero _ s) =
      Oka.Transfer.rst _ (show V ≤ ⊤ from le_top) (moduleCohomologyZero _ t)) :
    holomorphicFirstValue hf hg hb s = holomorphicFirstValue hf hg hb t := by
  change (holomorphicFirstGerm hf hg hb).app (D := ⊤) trivial (moduleCohomologyZero _ s) =
    (holomorphicFirstGerm hf hg hb).app (D := ⊤) trivial (moduleCohomologyZero _ t)
  rw [← (holomorphicFirstGerm hf hg hb).res le_top hv,
    ← (holomorphicFirstGerm hf hg hb).res le_top hv, h]

end ComplexGeometry
