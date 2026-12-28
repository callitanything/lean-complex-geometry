module

public import ComplexGeometry.LineBundle.Continuous.ContinuousFrame

/-!
# Gluing continuous frames on refinements
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace ANNS.CousinData
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace LineCocycle

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] (L : LineCocycle E M ι) (K : LineCocycle E M κ)

theorem isContinuouslyTrivial_of_refinement {τ : Type*} (U : τ → Set M)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)
    (a : τ → ι) (ha : ∀ i, U i ⊆ L.domain (a i)) (u : τ → M → ℂ)
    (hu : ∀ i, ContinuousOn (u i) (U i)) (hn : ∀ i x, x ∈ U i → u i x ≠ 0)
    (he : ∀ i j x, x ∈ U i → x ∈ U j → u i x = L.factor (a j) (a i) x * u j x) :
    L.IsContinuouslyTrivial := by
  choose b hb using hc
  let s (x : M) := L.factor (a (b x)) (L.indexAt x) x * u (b x) x
  have hs {i : τ} {j : ι} {y : M} (hi : y ∈ U i) (hj : y ∈ L.domain j) :
      L.coeff s j y = L.factor (a i) j y * u i y := by
    unfold coeff s
    rw [he (b y) i y (hb y) hi,← mul_assoc,← L.comp _ _ _ _ (ha _ (hb y)) (L.mem_domain y) hj,
      ← mul_assoc,← L.comp _ _ _ _ (ha _ hi) (ha _ (hb y)) hj]
  refine ⟨s,fun x ↦ mul_ne_zero (L.factor_ne_zero (ha _ (hb x)) (L.mem_domain x))
    (hn _ _ (hb x)),fun j x hx ↦ ?_⟩
  have h₁ := (L.regular (a (b x)) j).continuousOn.continuousAt
    (((L.domain _).isOpen.inter (L.domain _).isOpen).mem_nhds ⟨ha _ (hb x),hx⟩)
  have h₂ := (hu (b x)).continuousAt ((ho _).mem_nhds (hb x))
  apply ContinuousAt.continuousWithinAt
  apply (h₁.mul h₂).congr_of_eventuallyEq
  filter_upwards [(ho _).eventually_mem (hb x),(L.domain _).isOpen.eventually_mem hx] with y hy hy'
  exact hs hy hy'

theorem gaugeRelated_iff :
    GaugeRelated L.continuousCocycle K.continuousCocycle ↔
      (L.homLine K).IsContinuouslyTrivial := by
  refine ⟨fun h ↦ ?_,IsContinuouslyTrivial.gaugeRelated⟩
  obtain ⟨D,hd⟩ := h
  apply (L.homLine K).isContinuouslyTrivial_of_refinement D.W D.opened D.cover
    (fun i ↦ (D.l i,D.r i)) (fun i _ hi ↦ ⟨D.left i hi,D.right i hi⟩)
    (fun i x ↦ (D.ψ i x).val) (fun i ↦ Units.isEmbedding_val₀.continuousOn_iff.mp (D.cont i))
    (fun i x _ ↦ (D.ψ i x).ne_zero)
  intro i j x hi hj
  have he := congrArg Units.val (D.compatible_iff.mp hd i j x hi hj)
  rw [Units.val_mul,Units.val_mul,L.continuousCocycle_val (D.left i hi) (D.left j hj),
    K.continuousCocycle_val (D.right i hi) (D.right j hj)] at he
  change (D.ψ i x).val = (L.factor (D.l j) (D.l i) x ^ (-1 : ℤ) *
    K.factor (D.r j) (D.r i) x) * (D.ψ j x).val
  rw [zpow_neg,zpow_one,mul_assoc,← he,← mul_assoc,mul_comm _ (D.ψ i x).val,
    mul_assoc,inv_mul_cancel₀ (L.factor_ne_zero (D.left j hj) (D.left i hi)),mul_one]

theorem isContinuouslyTrivial_iff_gauge :
    L.IsContinuouslyTrivial ↔ GaugeRelated (trivial E M).continuousCocycle L.continuousCocycle := by
  rw [gaugeRelated_iff]
  have he (s : M → ℂ) (a : Unit) (i : ι) :
      ((trivial E M).homLine L).coeff s (a,i) = L.coeff s i := by
    funext x
    rw [homLine_coeff]
    exact div_one _
  have hd (a : Unit) (i : ι) : ((trivial E M).homLine L).domain (a,i) = L.domain i :=
    top_inf_eq (L.domain i)
  simp only [IsContinuouslyTrivial,Prod.forall,he,hd,forall_const]

end LineCocycle

end ComplexGeometry
