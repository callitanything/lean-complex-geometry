module

public import ComplexGeometry.LineBundle.Pullback.PullbackUnit
import ComplexGeometry.Sheaf.Coherent.FiniteCohomologyZero
public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.Sheaf.Coherent.FiniteCohomology

/-!
# Pullback of line bundle cohomology along finite closed maps
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

namespace LineCocycle

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M}

variable {κ : Type*} (K : LineCocycle E M κ) (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  [T2Space B] (hc : IsClosedMap i) (hf : ∀ y, (i ⁻¹' {y}).Finite)

/-- Pullback using exact direct image and the unit of the adjunction. -/
def finiteCohomologyPullback (q : ℕ) :
    K.cohomology q →ₗ[ℂ] (K.pullback hi).cohomology q :=
  (finiteDirectImageEquiv hi hc hf (K.pullback hi).moduleSheaf q).symm.toLinearMap.comp
    (moduleCohomologyMap q (K.pullbackUnit hi))

theorem finiteDirectImageEquiv_pullback (q : ℕ) (x : K.cohomology q) :
    finiteDirectImageEquiv hi hc hf (K.pullback hi).moduleSheaf q
      (K.finiteCohomologyPullback hi hc hf q x) =
    moduleCohomologyMap q (K.pullbackUnit hi) x :=
  LinearEquiv.apply_symm_apply _ _

theorem finiteCohomologyPullback_zero (x : K.cohomology 0) :
    (K.pullback hi).cohomologyZero (K.finiteCohomologyPullback hi hc hf 0 x) =
      K.pullbackSections hi (K.cohomologyZero x) := by
  have h := finiteDirectImageEquiv_zero hi hc hf (K.pullback hi).moduleSheaf
    (K.finiteCohomologyPullback hi hc hf 0 x)
  rw [K.finiteDirectImageEquiv_pullback, moduleCohomologyZero_naturality] at h
  apply (K.pullback hi).sectionsTopEquiv.injective
  simp only [cohomologyZero, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change moduleCohomologyZero (K.pullback hi).moduleSheaf _ = _
  rw [← h]
  let t : K.sectionsOn ⊤ := moduleCohomologyZero K.moduleSheaf x
  refine (K.pullbackUnit_app hi (U := ⊤) t).trans ?_
  change K.pullbackOn hi ⊤ t =
    K.pullbackOn hi ⊤ (K.sectionsTopEquiv (K.sectionsTopEquiv.symm t))
  rw [LinearEquiv.apply_symm_apply]

end LineCocycle

end ComplexGeometry
