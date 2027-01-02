module

public import ComplexGeometry.Fibration.RegularFiber.FiberPullback
import ComplexGeometry.LineBundle.Section.OnSubset.RestrictionGerm
import ComplexGeometry.Manifold.Derivative.LocalInverse

/-!
# Characterization of immersions by extension of holomorphic germs
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M} {b : B} {x : M}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)

namespace holomorphicGerms

variable [IsManifold 𝓘(ℂ,F) ∞ B]

theorem injective_mfderiv_of_surjective_pullback (h : Surjective (pullback (hi b))) :
    Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b) := by
  intro u v huv
  let c := chartAt F b
  have hc := isLocalDiffeomorphAt_chartAt (mem_chart_source F b)
  apply (hc.mfderivToContinuousLinearEquiv (by simp)).injective
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ) (V := F)
    (x := mfderiv 𝓘(ℂ,F) 𝓘(ℂ,F) c b u) (y := mfderiv 𝓘(ℂ,F) 𝓘(ℂ,F) c b v)).mpr
  intro g
  have hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ) ∞ g := g.contDiff.contMDiff
  have hgc : ContMDiffAt 𝓘(ℂ,F) 𝓘(ℂ) ∞ (g ∘ c) b := (hg _).comp _ hc.contMDiffAt
  obtain ⟨w,hw⟩ := h (ofFun hgc)
  obtain ⟨f,hf,rfl⟩ := exists_rep w
  rw [pullback_ofFun,ofFun_eq_iff] at hw
  have hd := hw.mfderiv_eq (I := 𝓘(ℂ,F)) (I' := 𝓘(ℂ))
  rw [mfderiv_comp b (hf.mdifferentiableAt (by simp)) ((hi b).mdifferentiableAt (by simp)),
    mfderiv_comp b ((hg _).mdifferentiableAt (by simp))
      (hc.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, g.fderiv] at hd
  exact (DFunLike.congr_fun hd u).symm.trans
    ((congrArg (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) f (i b)) huv).trans (DFunLike.congr_fun hd v))

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem surjective_fiberPullback_iff (x : M) :
    Surjective (fiberPullback hi x) ↔ Subsingleton ↥(i ⁻¹' {x}) ∧
      ∀ b, i b = x → Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b) := by
  constructor
  · refine fun h ↦ ⟨subsingleton_fiber_of_surjective hi h,?_⟩
    rintro a rfl
    exact injective_mfderiv_of_surjective_pullback hi
      (surjective_pullbackAt_of_surjective hi h (rfl : i a = i a))
  · rintro ⟨hs,hd⟩ v
    by_cases h : ∃ b, i b = x
    · obtain ⟨a,rfl⟩ := h
      let b : ↥(i ⁻¹' {i a}) := ⟨a,rfl⟩
      obtain ⟨u,hu⟩ := surjective_pullback_of_injective_mfderiv hi (hd a rfl) (v b)
      refine ⟨u,?_⟩
      funext c
      rw [Subsingleton.elim c b]
      exact hu
    · refine ⟨0,?_⟩
      funext c
      exact (h ⟨c.val,c.property⟩).elim

end holomorphicGerms

end ComplexGeometry
