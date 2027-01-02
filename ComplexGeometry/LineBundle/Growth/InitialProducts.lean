module

import ComplexGeometry.Analysis.Jet.Independence
import ComplexGeometry.Algebra.Polynomial.ExponentSums
public import ComplexGeometry.Algebra.Polynomial.ExponentBox
public import ComplexGeometry.Analysis.Jet.Initial
public import ComplexGeometry.LineBundle.Meromorphic.HomogeneousProducts
import ComplexGeometry.LineBundle.Meromorphic.IndependentRatios

/-!
# Independent products from the initial exponents in a frame
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Radial

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable {J : Type*} {n : ℕ} {m : MonomialOrder J}
  {a : Fin (n + 1) → J →₀ ℕ}

/-- Read the initial exponents in the same frame for the whole system. -/
theorem independent_products_of_initial (s : Fin (n + 1) → L.sections)
    (j : ι) (p : (J → ℂ) → M)
    (hf : ∀ i, HasInitial m (L.coeff (s i).val j ∘ p) (a i))
    (ha : LinearIndependent ℚ (fun i : Fin n ↦
      exponentVector (a i.succ) - exponentVector (a 0))) (D : ℕ) :
    LinearIndependent ℂ (fun u : {u : Fin (n + 1) → ℕ // ∑ i, u i = D} ↦
      homogeneousProduct s u.val u.property) := by
  classical
  let U := {u : Fin (n + 1) → ℕ // ∑ i, u i = D}
  let A (u : U) := ∑ i, u.val i • a i
  let F (u : U) := ∏ i, (L.coeff (s i).val j ∘ p) ^ u.val i
  have hi : Injective A := fun u v h ↦
    Subtype.ext (exponent_sums_injective ha (u.property.trans v.property.symm) h)
  have hF (u : U) : HasInitial m (F u) (A u) := hasInitial_prod fun i _ ↦ (hf i).pow _
  let e (x : M) : (L.power D).sections →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ (L.power D).coeff v.val j x
      map_add' := by intros; exact mul_add _ _ _
      map_smul' := by intros; exact mul_left_comm _ _ _ }
  have he (v : J → ℂ) (u : U) : e (p v) (homogeneousProduct s u.val u.property) = F u v := by
    simp only [F, Finset.prod_apply, Pi.pow_apply, comp_apply]
    exact coeff_homogeneousProduct s u.val u.property j (p v)
  rw [linearIndependent_iff']
  intro t c h w hw
  by_contra hn
  let S := t.filter fun u ↦ c u ≠ 0
  refine no_local_relation (s := S) (c := c) ⟨w, Finset.mem_filter.mpr ⟨hw, hn⟩⟩
    (fun u _ ↦ hF u) hi.injOn (fun u hu ↦ (Finset.mem_filter.mp hu).2)
    (Eventually.of_forall fun v ↦ ?_)
  have hh := congrArg (e (p v)) h
  rw [map_sum, map_zero] at hh
  simp only [map_smul, he, smul_eq_mul] at hh
  unfold S
  rw [Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl fun u _ ↦ ?_) hh
  by_cases hu : c u = 0 <;> simp [hu]

end ComplexGeometry.LineCocycle
