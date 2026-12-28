module

public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The nonlinear blocks of a substitution

Group terms with at least two factors by length. Bounding the total
order bounds each individual order by the preceding integer.
-/

@[expose] public noncomputable section

open Function Finset
open scoped Topology NNReal ENNReal

namespace ComplexGeometry.SeriesMajorant

def higher (n : ℕ) := univ.filter fun c : Composition n ↦ 2 ≤ c.length

theorem mem_higher {n : ℕ} {c : Composition n} :
    c ∈ higher n ↔ 2 ≤ c.length := by simp [higher]

theorem block_lt {n : ℕ} {c : Composition n} (h : c ∈ higher n) (i : Fin c.length) :
    c.blocksFun i < n := by
  have hl := mem_higher.mp h
  have hn : 0 < n := lt_of_lt_of_le (by omega : 0 < c.length) c.length_le
  exact (Composition.ne_single_iff hn).mp
    (mt (Composition.eq_single_iff_length hn).mp (by omega)) i

def encode (c : Σ n, Composition n) : Σ m, Fin m → ℕ :=
  ⟨c.2.length, c.2.blocksFun⟩

theorem encode_injective : Injective encode := by
  rintro ⟨n,c⟩ ⟨m,d⟩ h
  have he : c.blocks = d.blocks := by
    simpa only [encode,Composition.ofFn_blocksFun] using
      congrArg (fun p : Σ m, Fin m → ℕ ↦ List.ofFn p.2) h
  have hk := congrArg List.sum he
  rw [c.blocks_sum,d.blocks_sum] at hk
  subst m
  rw [Composition.ext he]

def words (N : ℕ) : Finset (Σ m, Fin m → ℕ) :=
  (Icc 2 (N+1)).sigma fun m ↦ Fintype.piFinset (fun _ : Fin m ↦ Icc 1 N)

theorem image_subset_words (N : ℕ) :
    ((Icc 2 (N+1)).sigma higher).image encode ⊆ words N := by
  rintro _ h
  obtain ⟨⟨n,c⟩,hc,rfl⟩ := mem_image.mp h
  have hd : c ∈ higher n := (mem_sigma.mp hc).2
  have hn : n ≤ N+1 := (mem_Icc.mp (mem_sigma.mp hc).1).2
  refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨mem_higher.mp hd,c.length_le.trans hn⟩,
    Fintype.mem_piFinset.mpr ?_⟩
  exact fun i ↦ mem_Icc.mpr ⟨c.one_le_blocksFun i,
    Nat.le_of_lt_succ (lt_of_lt_of_le (block_lt hd i) hn)⟩

/-- A scalar majorant for the nonlinear part in degree n. -/
def nonlinear (R : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ c ∈ higher n, R ^ c.length * ∏ i, a (c.blocksFun i)

theorem nonlinear_congr {a b : ℕ → ℝ} {n : ℕ} (R : ℝ) (h : ∀ k < n, a k = b k) :
    nonlinear R a n = nonlinear R b n :=
  sum_congr rfl fun _ hc ↦ congrArg (_ * ·) (prod_congr rfl fun i _ ↦ h _ (block_lt hc i))

theorem nonlinear_nonneg {R : ℝ} {a : ℕ → ℝ} {n : ℕ} (hR : 0 ≤ R)
    (h : ∀ k < n, 0 ≤ a k) : 0 ≤ nonlinear R a n :=
  sum_nonneg fun _ hc ↦ mul_nonneg (pow_nonneg hR _)
    (prod_nonneg fun i _ ↦ h _ (block_lt hc i))

end ComplexGeometry.SeriesMajorant
