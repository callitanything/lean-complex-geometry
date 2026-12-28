module

public import ComplexGeometry.Sheaf.DirectImage.Vanishing.AcyclicDirectImage
public import ComplexGeometry.LineBundle.Pullback.PullbackUnit
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler

/-!
# Pullback along maps with an acyclic unit
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]
  {p : M → N} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)

namespace LineCocycle

variable {κ : Type*} (K : LineCocycle F N κ)
  [IsIso (K.pullbackUnit hp)]
  (hz : ∀ n : ℕ, IsZero (higherDirectImage hp (K.pullback hp).moduleSheaf (n+1)))

/-- The cohomology comparison in the direction of the ordinary pullback. -/
def acyclicPullbackEquiv (q : ℕ) : K.cohomology q ≃ₗ[ℂ] (K.pullback hp).cohomology q :=
  (moduleCohomologyEquiv q (asIso (K.pullbackUnit hp))).trans
    (acyclicDirectImageEquiv hp (K.pullback hp).moduleSheaf hz q).symm

theorem acyclicDirectImageEquiv_pullback (q : ℕ) (x : K.cohomology q) :
    acyclicDirectImageEquiv hp (K.pullback hp).moduleSheaf hz q
        (K.acyclicPullbackEquiv hp hz q x) =
      moduleCohomologyMap q (K.pullbackUnit hp) x :=
  LinearEquiv.apply_symm_apply _ _

theorem acyclicPullbackEquiv_zero (x : K.cohomology 0) :
    (K.pullback hp).cohomologyZero (K.acyclicPullbackEquiv hp hz 0 x) =
      K.pullbackSections hp (K.cohomologyZero x) := by
  have h := acyclicDirectImageEquiv_zero hp hz (K.acyclicPullbackEquiv hp hz 0 x)
  rw [K.acyclicDirectImageEquiv_pullback,moduleCohomologyZero_naturality] at h
  apply (K.pullback hp).sectionsTopEquiv.injective
  simp only [cohomologyZero,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  change moduleCohomologyZero (K.pullback hp).moduleSheaf _ = _
  rw [← h]
  let t : K.sectionsOn ⊤ := moduleCohomologyZero K.moduleSheaf x
  refine (K.pullbackUnit_app hp (U := ⊤) t).trans ?_
  change K.pullbackOn hp ⊤ t =
    K.pullbackOn hp ⊤ (K.sectionsTopEquiv (K.sectionsTopEquiv.symm t))
  rw [LinearEquiv.apply_symm_apply]

include hz in
theorem holomorphicEulerChar_pullback_of_acyclic :
    (K.pullback hp).holomorphicEulerChar = K.holomorphicEulerChar :=
  (moduleEulerChar_eq_of_acyclic hp hz).trans
    (moduleEulerChar_eq_of_iso (asIso (K.pullbackUnit hp)).symm)

end LineCocycle

end ComplexGeometry
