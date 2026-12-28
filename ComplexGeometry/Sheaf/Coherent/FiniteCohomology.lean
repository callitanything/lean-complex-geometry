module

public import ComplexGeometry.Sheaf.Cohomology.Basic
public import ComplexGeometry.Sheaf.DirectImage.ExactDirectImage
public import ComplexGeometry.Sheaf.Finite.DirectImage.FiniteImageExact

/-!
# Cohomology and finite direct images on complex manifolds

Apply exactness on the underlying additive sheaves. The restriction
of scalars in the module pushforward preserves all constant functions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type} [TopologicalSpace N] [ChartedSpace F N] {p : M → N}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ p)

theorem scalarEnd_pushforward (A : SheafOfModules.{0} (holomorphicStructureSheaf E M))
    (c : ℂ) :
    (holomorphicPushforward hp).map (scalarEnd A c) =
      scalarEnd ((holomorphicPushforward hp).obj A) c := by
  ext U x
  rfl

variable [T2Space M] (hc : IsClosedMap p) (hf : ∀ y, Set.Finite (p ⁻¹' {y}))

/-- The finite direct image theorem for modules, in all degrees. -/
def finiteDirectImageEquiv (A : SheafOfModules.{0} (holomorphicStructureSheaf E M))
    (q : ℕ) :
    moduleCohomology A q ≃ₗ[ℂ] moduleCohomology ((holomorphicPushforward hp).obj A) q :=
  letI := preservesFiniteColimits_pushforward (TopCat.ofHom ⟨p, hp.continuous⟩) hc hf
  { toAddEquiv := exactDirectImageEquiv (TopCat.ofHom ⟨p, hp.continuous⟩) (additiveSheaf A) q
    map_smul' := by
      intro c x
      change exactDirectImageEquiv (TopCat.ofHom ⟨p, hp.continuous⟩) (additiveSheaf A) q
        (Sheaf.H.map (additiveSheafMap (scalarEnd A c)) q x) =
        Sheaf.H.map (additiveSheafMap (scalarEnd ((holomorphicPushforward hp).obj A) c)) q
          (exactDirectImageEquiv (TopCat.ofHom ⟨p, hp.continuous⟩) (additiveSheaf A) q x)
      rw [← scalarEnd_pushforward hp A c]
      exact exactDirectImageEquiv_naturality (TopCat.ofHom ⟨p, hp.continuous⟩)
        (additiveSheafMap (scalarEnd A c)) q x
  }

theorem finiteDirectImageEquiv_naturality
    {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
    (f : A ⟶ B) (q : ℕ) (x : moduleCohomology A q) :
    finiteDirectImageEquiv hp hc hf B q (moduleCohomologyMap q f x) =
      moduleCohomologyMap q ((holomorphicPushforward hp).map f)
        (finiteDirectImageEquiv hp hc hf A q x) := by
  let := preservesFiniteColimits_pushforward (TopCat.ofHom ⟨p, hp.continuous⟩) hc hf
  exact exactDirectImageEquiv_naturality (TopCat.ofHom ⟨p, hp.continuous⟩)
    (additiveSheafMap f) q x

end ComplexGeometry
