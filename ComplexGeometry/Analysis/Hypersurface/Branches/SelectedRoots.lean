module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Positivity.Finset

/-!
# Products of selected holomorphic branches

A selection that is locally constant on the finite graph has an
analytic product of linear factors. Local labels suffice, since the
product is invariant under permutation.
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : E → Finset ℂ} {a : E} {A : Set (E × ℂ)}

/-- Product of the linear factors belonging to a selected subset of the graph. -/
def selectedRootProduct (S : E → Finset ℂ) (A : Set (E × ℂ)) (p : E × ℂ) : ℂ :=
  ∏ z ∈ S p.1, if (p.1, z) ∈ A then p.2 - z else 1

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem selectedRootProduct_eq_zero_iff (p : E × ℂ) :
    selectedRootProduct S A p = 0 ↔ p.2 ∈ S p.1 ∧ p ∈ A := by
  rw [selectedRootProduct, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨z, hz, h⟩
    by_cases ha : (p.1, z) ∈ A
    · simp only [ite_eq_left ha, sub_eq_zero] at h
      subst z
      exact ⟨hz, ha⟩
    · simp [ha] at h
  · rintro ⟨hz, ha⟩
    exact ⟨p.2, hz, by simp [ha]⟩

theorem analyticAt_selectedRootProduct
    (hs : ∀ z ∈ S a, ∃ f : E → ℂ, AnalyticAt ℂ f a ∧ f a = z ∧ ∀ᶠ b in 𝓝 a, f b ∈ S b)
    (hc : ∀ᶠ b in 𝓝 a, (S b).card = (S a).card)
    (ha : ∀ z ∈ S a, ∀ᶠ q : E × ℂ in 𝓝 (a, z),
      q.2 ∈ S q.1 → (q ∈ A ↔ (a, z) ∈ A)) (w : ℂ) :
    AnalyticAt ℂ (selectedRootProduct S A) (a, w) := by
  classical
  let T := {z // z ∈ S a}
  have hbranch (z : T) : ∃ f : E → ℂ, AnalyticAt ℂ f a ∧ f a = z.val ∧
      ∀ᶠ b in 𝓝 a, f b ∈ S b := hs z.val z.property
  choose f hf hf0 hmem using hbranch
  have hinj (i j : T) (hij : i ≠ j) : ∀ᶠ b in 𝓝 a, f i b ≠ f j b := by
    have hh : f i a - f j a ≠ 0 := by
      rw [hf0, hf0, sub_ne_zero]
      exact fun he ↦ hij (Subtype.ext he)
    exact ((hf i).continuousAt.sub (hf j).continuousAt).eventually_ne hh |>.mono
      (fun b hb ↦ sub_ne_zero.mp hb)
  have hinjs : ∀ᶠ b in 𝓝 a, ∀ i j : T, i ≠ j → f i b ≠ f j b := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · subst j
      exact Filter.Eventually.of_forall (fun _ h ↦ (h rfl).elim)
    · filter_upwards [hinj i j hij] with b hb _
      exact hb
  have hall : ∀ᶠ b in 𝓝 a, (∀ i : T, f i b ∈ S b) ∧ Function.Injective (fun i : T ↦ f i b) := by
    filter_upwards [eventually_all.mpr hmem, hinjs] with b hb hi
    refine ⟨hb, ?_⟩
    intro i j he
    by_contra hij
    exact (hi i j hij) he
  have hsel (i : T) : ∀ᶠ b in 𝓝 a, (b, f i b) ∈ A ↔ (a, i.val) ∈ A := by
    have ht : Tendsto (fun b : E ↦ (b, f i b)) (𝓝 a) (𝓝 (a, i.val)) := by
      have hc : ContinuousAt (fun b : E ↦ (b, f i b)) a := continuousAt_id.prodMk (hf i).continuousAt
      simpa only [hf0] using hc.tendsto
    filter_upwards [ht.eventually (ha i.val i.property), hmem i] with b hb hm
    exact hb hm
  let P : E × ℂ → ℂ := fun p ↦ ∏ i : T, if (a, i.val) ∈ A then p.2 - f i p.1 else 1
  have hP : AnalyticAt ℂ P (a, w) := by
    change AnalyticAt ℂ (fun p : E × ℂ ↦ ∏ i : T, if (a, i.val) ∈ A then p.2 - f i p.1 else 1) (a, w)
    apply Finset.analyticAt_fun_prod
    intro i hi
    split_ifs
    · exact analyticAt_snd.sub ((hf i).comp analyticAt_fst)
    · exact analyticAt_const
  apply hP.congr
  have hbase : ∀ᶠ b in 𝓝 a, (S b) = Finset.univ.image (fun i : T ↦ f i b) := by
    filter_upwards [hall, hc] with b hb hcard
    have hsub : Finset.univ.image (fun i : T ↦ f i b) ⊆ S b := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact hb.1 i
    have hci : (Finset.univ.image (fun i : T ↦ f i b)).card = (S a).card := by
      have hInj : Set.InjOn (fun i : T ↦ f i b) (↑(Finset.univ : Finset T)) :=
        fun i _ j _ hij ↦ hb.2 hij
      rw [Finset.card_image_iff.mpr hInj]
      simp [T]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hci])).symm
  have heq : ∀ᶠ b in 𝓝 a, ∀ i : T, (b, f i b) ∈ A ↔ (a, i.val) ∈ A :=
    eventually_all.mpr hsel
  filter_upwards [continuous_fst.continuousAt.eventually hbase,
    continuous_fst.continuousAt.eventually heq,
    continuous_fst.continuousAt.eventually hall] with p hb hs' hi
  change (∏ i : T, (if (a, i.val) ∈ A then p.2 - f i p.1 else 1)) = selectedRootProduct S A p
  have hInj : Set.InjOn (fun i : T ↦ f i p.1) (↑(Finset.univ : Finset T)) :=
    fun i _ j _ hij ↦ hi.2 hij
  rw [selectedRootProduct, hb, Finset.prod_image hInj]
  apply Finset.prod_congr rfl
  intro i hi'
  rw [hs' i]

end ComplexGeometry
