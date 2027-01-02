module

import ComplexGeometry.Topology.FiberBundle.LocalProduct.BundleTubes
public import Mathlib.Topology.PartitionOfUnity

/-!
# Induction along homotopies with compact support

A property of maps that can be transported in one chart at a time is
preserved by a homotopy stationary off a compact set. The proof keeps
any prescribed stationary subset fixed.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace ComplexGeometry

variable {D B ι : Type*} [TopologicalSpace D] [TopologicalSpace B]
  {K A : Set D} {U : ι → Set B} {H : ℝ → D → B}
  {P : (D → B) → Prop}

/-- A local step between maps, using one open set where the maps differ. -/
def LocalStep (U : Set B) (f g : D → B) : Prop :=
  ∀ x, (f x ∈ U ∧ g x ∈ U) ∨ f =ᶠ[𝓝 x] g

omit [TopologicalSpace B] in
theorem LocalStep.symm {U : Set B} {f g : D → B} (h : LocalStep U f g) :
    LocalStep U g f := fun x ↦ (h x).imp And.symm EventuallyEq.symm

theorem homotopy_local_induction (hH : Continuous (Function.uncurry H))
    (hK : ∀ x ∉ K, ∀ t, H t x = H 0 x) (hA : ∀ x ∈ A, ∀ t, H t x = H 0 x)
    (hs : ∀ i f g, Continuous f → Continuous g → EqOn f g A →
      LocalStep (U i) f g → P f → P g)
    {n : ℕ} (i : Fin n → ι) (p : PartitionOfUnity (Fin n) D K)
    {ε s t : ℝ} (hst : |s - t| < ε)
    (hp : ∀ j x, x ∈ tsupport (p j) → ∀ a : ℝ, |a - t| < ε → H a x ∈ U (i j)) :
    P (H t) ↔ P (H s) := by
  let a := fun (S : Finset (Fin n)) (x : D) ↦ t + (s - t) * ∑ j ∈ S, p j x
  let f := fun (S : Finset (Fin n)) (x : D) ↦ H (a S x) x
  have hf (S) : Continuous (f S) := by
    change Continuous (Function.uncurry H ∘ (fun x ↦ (a S x, x)))
    apply hH.comp
    unfold a
    fun_prop
  have hnear (S : Finset (Fin n)) (x) : |a S x - t| < ε := by
    have h₀ : 0 ≤ ∑ j ∈ S, p j x := Finset.sum_nonneg (fun j _ ↦ p.nonneg j x)
    have h₁ : ∑ j ∈ S, p j x ≤ 1 :=
      le_trans (Finset.sum_le_univ_sum_of_nonneg (fun j ↦ p.nonneg j x))
        (by simpa only [finsum_eq_sum_of_fintype] using p.sum_le_one x)
    dsimp only [a]
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg h₀]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) h₁) hst
  have hind (S : Finset (Fin n)) : P (H t) ↔ P (f S) := by
    induction S using Finset.induction_on with
    | empty => simp [f, a]
    | @insert j S hj ih =>
      have he : EqOn (f S) (f (insert j S)) A := fun x hx ↦
        (hA x hx _).trans (hA x hx _).symm
      have hl : LocalStep (U (i j)) (f S) (f (insert j S)) := by
        intro x
        by_cases hx : x ∈ tsupport (p j)
        · exact Or.inl ⟨hp j x hx _ (hnear S x), hp j x hx _ (hnear _ x)⟩
        · right
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
          simp only [f, a, Finset.sum_insert hj, hy, Pi.zero_apply, zero_add]
      exact ih.trans ⟨hs _ _ _ (hf _) (hf _) he hl, hs _ _ _ (hf _) (hf _) he.symm hl.symm⟩
  have hu : f Finset.univ = H s := by
    funext x
    by_cases hx : x ∈ K
    · have he := p.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at he
      simp [f, a, he]
    · exact (hK x hx _).trans (hK x hx _).symm
  rw [← hu]
  exact hind _

theorem homotopy_induction_of_compact_support [NormalSpace D] [ParacompactSpace D] [T2Space D]
    (hK : IsCompact K) (U : ι → Set B) (ho : ∀ i, IsOpen (U i)) (hc : ∀ b, ∃ i, b ∈ U i)
    (hH : Continuous (Function.uncurry H)) (hrel : ∀ x ∉ K, ∀ t, H t x = H 0 x)
    (hA : ∀ x ∈ A, ∀ t, H t x = H 0 x)
    (hs : ∀ i f g, Continuous f → Continuous g → EqOn f g A →
      LocalStep (U i) f g → P f → P g)
    (hp : P (H 0)) (u : ℝ) : P (H u) := by
  have hl (t : ℝ) : ∀ᶠ s in 𝓝 t, P (H t) ↔ P (H s) := by
    obtain ⟨ε, hε, n, i, p, he⟩ := exists_partition_homotopy_tubes hK U ho hc hH t
    filter_upwards [Metric.ball_mem_nhds t hε] with s hs'
    apply homotopy_local_induction hH hrel hA hs i p _ he
    simpa [Metric.mem_ball, Real.dist_eq] using hs'
  let S := {t | P (H t)}
  have hS : IsClopen S := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun t ht ↦ (hl t).mono fun _ he ↦ mt he.mpr ht
    · exact isOpen_iff_mem_nhds.mpr fun t ht ↦ (hl t).mono fun _ he ↦ he.mp ht
  exact (show u ∈ S by rw [hS.eq_univ ⟨0, hp⟩]; trivial)

end ComplexGeometry
