module

public import ComplexGeometry.Manifold.Hermitian.HodgeDolbeault
public import ComplexGeometry.Manifold.OneForm.Cohomology.DeRhamPeriods
public import ComplexGeometry.Manifold.Topology.CompactHomology
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Sheaf.HolomorphicForm.DegreeZero

/-!
# Hodge numbers of compact Kähler manifolds

The Hodge number `h^{p,q}` is the dimension of the cohomology of degree `q` of the sheaf of
holomorphic `p`-forms. On a compact Kähler manifold the Betti number of degree `k` is the sum of the
numbers `h^{p,q}` with `p + q = k`, and `h^{p,q} = h^{q,p}`. Hence the odd Betti numbers are even.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry
open FormComparison ANNSComparison HermitianMetric Module
open scoped Manifold ContDiff ComplexConjugate TauCeti.ComplexManifold

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] [T2Space M]

/-- The Hodge number `h^{p,q} = dim H^q(X, Ω^p)`. -/
def hodgeNumber (p q : ℕ) : ℕ :=
  finrank ℂ (moduleCohomology (HolomorphicForm.moduleSheaf E M p) q)

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
/-- The Hodge number `h^{0,q}` is the dimension of the cohomology of the structure sheaf. -/
theorem hodgeNumber_zero_left (q : ℕ) :
    hodgeNumber E M 0 q = finrank ℂ (holomorphicCohomology E M q) :=
  (moduleCohomologyEquiv (q := q) (HolomorphicForm.zeroIso E M)).finrank_eq.symm

variable {E M} {g : HermitianMetric E M} (hg : g.IsKahler)
include hg

theorem finrank_hodgePiece {k p q : ℕ} (h : p + q = k) :
    finrank ℂ (hodgePiece E M k p q) = hodgeNumber E M p q := by
  subst h
  let e : E ≃L[ℂ] (Fin (finrank ℂ E) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact (hodgePieceEquiv e hg).finrank_eq

theorem finite_hodgePiece {k p q : ℕ} (h : p + q = k) :
    Module.Finite ℂ (hodgePiece E M k p q) := by
  subst h
  let e : E ≃L[ℂ] (Fin (finrank ℂ E) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have := finiteDimensional_holomorphicForm_cohomology E M p q
  exact Module.Finite.equiv (hodgePieceEquiv e hg).symm

/-- **Symmetry of Hodge numbers.** -/
theorem hodgeNumber_symm (p q : ℕ) : hodgeNumber E M p q = hodgeNumber E M q p := by
  rw [← finrank_hodgePiece hg rfl, ← finrank_hodgePiece hg (add_comm q p)]
  let c : hodgePiece E M (p + q) p q ≃+ hodgePiece E M (p + q) q p :=
    { toFun := fun a ↦ ⟨conjDeRham a.val, (conjDeRham_mem_hodgePiece rfl).mpr a.property⟩
      invFun := fun a ↦
        ⟨conjDeRham a.val, (conjDeRham_mem_hodgePiece (add_comm q p)).mpr a.property⟩
      left_inv := fun a ↦ Subtype.ext (conjDeRham_conjDeRham a.val)
      right_inv := fun a ↦ Subtype.ext (conjDeRham_conjDeRham a.val)
      map_add' := fun a b ↦ Subtype.ext (map_add conjDeRham a.val b.val) }
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (starRingEnd ℂ) c
    (starRingAut (R := ℂ)).bijective fun r a ↦ Subtype.ext (conjDeRham.map_smulₛₗ r a.val))

/-- The Hodge decomposition as a linear equivalence. -/
def hodgeEquiv (k : ℕ) :
    DirectSum (Finset.antidiagonal k) (fun pq ↦ hodgePiece E M k pq.val.1 pq.val.2) ≃ₗ[ℂ]
      ComplexDeRham E M k :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap
    fun pq : Finset.antidiagonal k ↦ hodgePiece E M k pq.val.1 pq.val.2) (hodge_decomposition hg k)

theorem finite_complexDeRham (k : ℕ) : Module.Finite ℂ (ComplexDeRham E M k) := by
  classical
  have hf (pq : Finset.antidiagonal k) : Module.Finite ℂ (hodgePiece E M k pq.val.1 pq.val.2) :=
    finite_hodgePiece hg (Finset.mem_antidiagonal.mp pq.property)
  have := Module.Finite.equiv (DirectSum.linearEquivFunOnFintype ℂ (Finset.antidiagonal k)
    fun pq ↦ hodgePiece E M k pq.val.1 pq.val.2).symm
  exact Module.Finite.equiv (hodgeEquiv hg k)

/-- **The dimension of de Rham cohomology** is the sum of the Hodge numbers. -/
theorem finrank_complexDeRham (k : ℕ) : finrank ℂ (ComplexDeRham E M k) =
    ∑ pq ∈ Finset.antidiagonal k, hodgeNumber E M pq.1 pq.2 := by
  classical
  have hf (pq : Finset.antidiagonal k) : Module.Finite ℂ (hodgePiece E M k pq.val.1 pq.val.2) :=
    finite_hodgePiece hg (Finset.mem_antidiagonal.mp pq.property)
  rw [← (hodgeEquiv hg k).finrank_eq, finrank_directSum,
    ← Finset.sum_coe_sort (Finset.antidiagonal k) fun pq ↦ hodgeNumber E M pq.1 pq.2]
  exact Finset.sum_congr rfl fun pq _ ↦
    finrank_hodgePiece hg (Finset.mem_antidiagonal.mp pq.property)

/-- On a compact Kähler manifold the dimension of complex de Rham cohomology is the rank of integral
homology. -/
theorem finrank_complexDeRham_eq_finrank_integralHomology (k : ℕ) :
    finrank ℂ (ComplexDeRham E M k) = finrank ℤ (IntegralHomology M k) := by
  have := finite_complexDeRham hg k
  have hR : Module.Finite ℝ (ComplexDeRham E M k) := Module.Finite.trans ℂ _
  let P := complexDeRhamParts E M k
  have hP : Module.Finite ℝ
      (TauCeti.deRhamCohomology 𝓘(ℝ, E) M k × TauCeti.deRhamCohomology 𝓘(ℝ, E) M k) :=
    Module.Finite.equiv P
  have hD : Module.Finite ℝ (TauCeti.deRhamCohomology 𝓘(ℝ, E) M k) :=
    Module.Finite.of_surjective (LinearMap.fst ℝ _ (TauCeti.deRhamCohomology 𝓘(ℝ, E) M k))
      Prod.fst_surjective
  have h := P.finrank_eq
  rw [finrank_prod, finrank_real_of_complex, ← two_mul] at h
  rw [← finrank_deRhamCohomology E M k]
  omega

/-- The rank of integral homology of degree `k` is the sum of the Hodge numbers `h^{p,q}` with
`p + q = k`. -/
theorem finrank_integralHomology_eq_sum_hodgeNumber (k : ℕ) : finrank ℤ (IntegralHomology M k) =
    ∑ pq ∈ Finset.antidiagonal k, hodgeNumber E M pq.1 pq.2 := by
  rw [← finrank_complexDeRham_eq_finrank_integralHomology hg, finrank_complexDeRham hg]

/-- **Betti numbers and Hodge numbers.** The Betti number of degree `k` is the sum of the Hodge
numbers `h^{p,q}` with `p + q = k`. -/
theorem bettiNumber_eq_sum_hodgeNumber (k : ℕ) : bettiNumber M k =
    ((∑ pq ∈ Finset.antidiagonal k, hodgeNumber E M pq.1 pq.2 : ℕ) : ℕ∞) := by
  have h : bettiNumber M k ≠ ⊤ := by
    rw [bettiNumber_eq_finrank_rationalCohomology_compact E M k]
    exact ENat.natCast_ne_top _
  rw [← finrank_integralHomology_eq_sum_hodgeNumber hg, ← bettiNumber_toNat, ENat.natCast_toNat h]

/-- On a compact Kähler manifold the first Betti number is twice the irregularity. -/
theorem firstBettiNumber_eq_twice_irregularity : firstBettiNumber M =
    ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) := by
  rw [firstBettiNumber, bettiNumber_eq_sum_hodgeNumber hg,
    show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from rfl, Finset.sum_pair (by decide),
    hodgeNumber_symm hg 1 0, hodgeNumber_zero_left, two_mul]

/-- **Odd Betti numbers of a compact Kähler manifold are even.** -/
theorem even_finrank_integralHomology {k : ℕ} (hk : Odd k) :
    Even (finrank ℤ (IntegralHomology M k)) := by
  rw [finrank_integralHomology_eq_sum_hodgeNumber hg, ← ZMod.natCast_eq_zero_iff_even,
    Nat.cast_sum]
  refine Finset.sum_involution (fun pq _ ↦ pq.swap) (fun pq _ ↦ ?_) (fun pq hpq _ h ↦ ?_)
    (fun pq hpq ↦ Finset.mem_antidiagonal.mpr
      ((add_comm pq.2 pq.1).trans (Finset.mem_antidiagonal.mp hpq))) (fun pq _ ↦ pq.swap_swap)
  · rw [Prod.fst_swap, Prod.snd_swap, hodgeNumber_symm hg pq.2 pq.1]
    exact CharTwo.add_self_eq_zero _
  · have h₁ : pq.2 = pq.1 := congrArg Prod.fst h
    have h₂ := Finset.mem_antidiagonal.mp hpq
    obtain ⟨m, rfl⟩ := hk
    omega

end ComplexGeometry
