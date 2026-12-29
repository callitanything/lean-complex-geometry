module

public import ComplexGeometry.Analysis.Jet.Initial

/-!
# Distinct initial exponents preclude local cancellation
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Radial

open Filter MvPolynomial
open scoped Topology

variable {ι I : Type*} {m : MonomialOrder ι}
  {f : (ι → ℂ) → ℂ} {a : ι →₀ ℕ}

private theorem lower_limit {n : ℕ} (hn : n < a.degree) (hf : HasInitial m f a)
    (v : ι → ℂ) : Tendsto (fun t : ℂ ↦ f (t • v) / t ^ n) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨P, _, _, _, h⟩ := hf
  have ht := (tendsto_nhdsWithin_of_tendsto_nhds
    (s := {0}ᶜ) (show Tendsto (fun z : ℂ ↦ z) (𝓝 0) (𝓝 0) from tendsto_id)).pow (a.degree - n)
  rw [zero_pow (Nat.sub_pos_of_lt hn).ne'] at ht
  have hl := (h v).mul ht
  rw [mul_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have ht0 : t ≠ 0 := ht'
  change f (t • v) / t ^ a.degree * t ^ (a.degree - n) = _
  rw [pow_sub₀ _ ht0 hn.le]
  field_simp

private theorem separate {P : I → MvPolynomial ι ℂ} {c : I → ℂ} {s : Finset I}
    (hs : s.Nonempty) (hp : ∀ i ∈ s, P i ≠ 0) (hc : ∀ i ∈ s, c i ≠ 0)
    (ha : InjOn (fun i ↦ m.degree (P i)) s) :
    ∑ i ∈ s, C (c i) * P i ≠ 0 := by
  classical
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image (fun i ↦ m.toSyn (m.degree (P i))) hs
  intro he
  have h := congrArg (fun p : MvPolynomial ι ℂ ↦ p.coeff (m.degree (P k))) he
  rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finset.sum_eq_single_of_mem k hk] at h
  · rw [coeff_C_mul] at h
    exact mul_ne_zero (hc k hk) (m.coeff_degree_ne_zero_iff.mpr (hp k hk)) h
  · intro i hi hne
    have hlt := (hmax i hi).lt_of_ne fun eq ↦ hne (ha hi hk (m.toSyn.injective eq))
    rw [coeff_C_mul, m.coeff_eq_zero_of_lt hlt, mul_zero]

/-- The relation need only hold on some neighbourhood of the origin. -/
theorem no_local_relation {s : Finset I} {F : I → (ι → ℂ) → ℂ}
    {A : I → ι →₀ ℕ} {c : I → ℂ} (hs : s.Nonempty)
    (h : ∀ i ∈ s, HasInitial m (F i) (A i)) (ha : InjOn A s)
    (hc : ∀ i ∈ s, c i ≠ 0) :
    ¬ ∀ᶠ v in 𝓝 0, ∑ i ∈ s, c i * F i v = 0 := by
  classical
  intro he
  have hh := h
  choose! P hp hp' hP ht using hh
  obtain ⟨k, hk, hmin⟩ := s.exists_min_image (fun i ↦ (A i).degree) hs
  let n := (A k).degree
  let t := s.filter fun i ↦ (A i).degree = n
  have ht' : ∀ i ∈ t, i ∈ s ∧ (A i).degree = n := fun _ hi ↦ Finset.mem_filter.mp hi
  refine separate (m := m) (P := P) (c := c) (s := t) ⟨k, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
    (fun i hi ↦ hp i (ht' i hi).1) (fun i hi ↦ hc i (ht' i hi).1) ?_ ?_
  · intro i hi j hj hij
    dsimp only at hij
    rw [hP i (ht' i hi).1, hP j (ht' j hj).1] at hij
    exact ha (ht' i hi).1 (ht' j hj).1 hij
  · refine IsHomogeneous.eq_zero_of_forall_eval_eq_zero (n := n)
      (IsHomogeneous.sum _ _ _ fun i hi ↦ ?_) ?_
    · exact ((ht' i hi).2 ▸ hp' i (ht' i hi).1 : (P i).IsHomogeneous n).C_mul _
    intro v
    have hlim : Tendsto (fun z : ℂ ↦ ∑ i ∈ s, c i * (F i (z • v) / z ^ n))
        (𝓝[≠] 0) (𝓝 (∑ i ∈ s, if (A i).degree = n then c i * eval v (P i) else 0)) := by
      apply tendsto_finsetSum
      intro i hi
      split_ifs with hn
      · rw [← hn]
        exact (ht i hi v).const_mul _
      · simpa only [mul_zero] using
          (lower_limit ((hmin i hi).lt_of_ne (Ne.symm hn)) (h i hi) v).const_mul (c i)
    have hv : Tendsto (fun z : ℂ ↦ z • v) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ)
        (show Tendsto (fun z : ℂ ↦ z) (𝓝 0) (𝓝 0) from tendsto_id)).smul (tendsto_const_nhds (x := v))
    have hz := hlim.congr' (f₂ := fun _ ↦ (0 : ℂ)) (by
      filter_upwards [hv.eventually he] with z hz
      simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, hz, zero_mul])
    rw [map_sum]
    simpa only [t, map_mul, eval_C, Finset.sum_filter] using
      (tendsto_nhds_unique hz tendsto_const_nhds)

end ComplexGeometry.Radial
