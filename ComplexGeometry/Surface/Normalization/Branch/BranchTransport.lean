module

import ComplexGeometry.Curve.Normalization.Uniqueness
import ComplexGeometry.Surface.Normalization.Local.PuncturedSupport
public import ComplexGeometry.Surface.Normalization.Branch.BranchSum
import ComplexGeometry.Divisor.Multiplicity.OrderPullback
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Transport of orders under a change of normalization
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X} {x : X} {b : B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] {A : Type} [TopologicalSpace A]
  [ChartedSpace ℂ A] [IsManifold 𝓘(ℂ) ∞ A] [T2Space A] {j : A → X}

namespace IsCurveNormalization

variable (h : IsCurveNormalization E S i) (k : IsCurveNormalization E S j)

variable {κ : Type*} {K : LineCocycle E X κ}

include h k in
theorem existsUnique_equiv_of_analytic [T2Space X] (ha : IsAnalyticHypersurface E S)
    (d : Module.finrank ℂ E = 2) :
    ∃! e : A ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ B, i ∘ e = j :=
  h.existsUnique_equiv k (fun x _ ↦ ha.eventually_slice_surface d x)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space B] [T2Space A] in
theorem branchOrder_equiv {e : A ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ B}
    (he : i ∘ e = j) (t : K.sections) (a : A) :
    h.branchOrder t (e a) = k.branchOrder t a := by
  subst j
  have hv := (K.pullback h.holomorphic).vanishingOrder_pullbackSections e.contMDiff
    (K.pullbackSections h.holomorphic t) a
  have hm : ramificationIndexAt e a = 1 :=
    ramificationIndexAt_eq_one_of_leftInverse (e.contMDiff a)
      (e.symm.contMDiff (e a)) (Eventually.of_forall e.symm_apply_apply)
  rw [hm,mul_one] at hv
  exact hv.symm

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space B] [T2Space A] in
theorem sum_branchOrder_equiv {e : A ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ B}
    (he : i ∘ e = j) (t : K.sections) (x : X) :
    ∑ b ∈ (h.finite x).toFinset, (h.branchOrder t b).toNat =
      ∑ a ∈ (k.finite x).toFinset, (k.branchOrder t a).toNat := by
  symm
  refine Finset.sum_bij (fun a _ ↦ e a) ?_ (fun _ _ _ _ eq ↦ e.injective eq) ?_
    (fun a _ ↦ congrArg ENat.toNat (h.branchOrder_equiv k he t a).symm)
  · intro a ha
    exact (h.finite x).mem_toFinset.mpr ((congrFun he a).trans ((k.finite x).mem_toFinset.mp ha))
  intro b hb
  refine ⟨e.symm b,(k.finite x).mem_toFinset.mpr ?_,e.apply_symm_apply b⟩
  change j (e.symm b) = x
  rw [← he,comp_apply,e.apply_symm_apply]
  exact (h.finite x).mem_toFinset.mp hb

end IsCurveNormalization

end ComplexGeometry
