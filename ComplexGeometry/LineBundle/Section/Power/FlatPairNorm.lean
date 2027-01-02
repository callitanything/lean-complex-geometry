module
public import ComplexGeometry.Manifold.Function.WeightedNorm
import ComplexGeometry.LineBundle.Section.Power.IntegralFlatNorm
import ComplexGeometry.LineBundle.Section.Identity
public import ComplexGeometry.LineBundle.Section.Power.IntegralFlatFrames

/-! # Balanced norms of sections in common flat frames -/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
namespace ComplexGeometry.LineCocycle.IntegralFlatFrames

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [PreconnectedSpace X] {ι κ : Type*}
  {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}

/-- Common flat frame multipliers cannot be balanced by positive real powers
when both sections are nonzero at one point and the first has a zero. -/
theorem no_balance_of_sections (D : IntegralFlatFrames L U z m)
    (Q : IntegralFlatFrames K U z m) (hcover : D.cover = Q.cover) (hm : 0 < m)
    (s : L.sections) (t : K.sections) (x y : X)
    (hx : s.val x ≠ 0 ∧ t.val x ≠ 0) (hy : s.val y = 0)
    (r q : ℝ) (hr : 0 < r) (hq : 0 < q) :
    ‖D.multiplier‖ ^ r * ‖Q.multiplier‖ ^ q ≠ 1 := by
  let Q' := Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem
  let u : ∀ i, HolomorphicFunction E (D.cover i) :=
    fun i ↦ ⟨D.coefficient s i,D.coefficient_contMDiff s i⟩
  let v : ∀ i, HolomorphicFunction E (D.cover i) :=
    fun i ↦ ⟨Q'.coefficient t i,Q'.coefficient_contMDiff t i⟩
  have ht (i j : X) (a : (D.cover i ⊓ D.cover j : Opens X)) :
      ‖u j (Opens.inclusion inf_le_right a)‖ =
          ‖D.multiplier‖ ^ refinedIntegralTransition U D.cover D.refines z i j a *
            ‖u i (Opens.inclusion inf_le_left a)‖ ∧
      ‖v j (Opens.inclusion inf_le_right a)‖ =
          ‖Q.multiplier‖ ^ refinedIntegralTransition U D.cover D.refines z i j a *
            ‖v i (Opens.inclusion inf_le_left a)‖ := by
    constructor
    · change ‖D.coefficient s j (Opens.inclusion inf_le_right a)‖ = _
      rw [D.coefficient_change s i j a, norm_mul, D.norm_frameTransition hm i j a]
      rfl
    · change ‖Q'.coefficient t j (Opens.inclusion inf_le_right a)‖ = _
      rw [Q'.coefficient_change t i j a, norm_mul, Q'.norm_frameTransition hm i j a]
      rfl
  apply no_balance_of_weighted_sections D.cover D.mem u v ‖D.multiplier‖ ‖Q.multiplier‖ r q
    (norm_pos_iff.mpr D.multiplier_ne_zero) (norm_pos_iff.mpr Q.multiplier_ne_zero)
    hr hq (fun i j a ↦ refinedIntegralTransition U D.cover D.refines z i j a) ht x y
  · exact ⟨(D.coefficient_eq_zero_iff s x ⟨x,D.mem x⟩).not.mpr hx.1,
      (Q'.coefficient_eq_zero_iff t x ⟨x,D.mem x⟩).not.mpr hx.2⟩
  · exact (D.coefficient_eq_zero_iff s y ⟨y,D.mem y⟩).mpr hy


/-- A nonzero section with a zero cannot have unit-modulus multiplier. -/
theorem norm_multiplier_ne_one_of_section_zero (D : IntegralFlatFrames L U z m) (hm : 0 < m)
    (s : L.sections) (x y : X) (hx : s.val x ≠ 0) (hy : s.val y = 0) :
    ‖D.multiplier‖ ≠ 1 := by
  intro h
  have hn := no_balance_of_sections D D rfl hm s s x y ⟨hx,hx⟩ hy 1 1 (by norm_num) (by norm_num)
  exact hn (by simp [h])

/-- With zeros for both nonzero sections, the logarithms of the two multiplier
norms are nonzero and have the same sign. -/
theorem log_norm_multiplier_mul_pos (D : IntegralFlatFrames L U z m)
    (Q : IntegralFlatFrames K U z m) (hcover : D.cover = Q.cover) (hm : 0 < m)
    (s : L.sections) (t : K.sections) (x y w : X)
    (hx : s.val x ≠ 0 ∧ t.val x ≠ 0) (hy : s.val y = 0) (hw : t.val w = 0) :
    0 < Real.log ‖D.multiplier‖ * Real.log ‖Q.multiplier‖ := by
  have hD : 0 < ‖D.multiplier‖ := norm_pos_iff.mpr D.multiplier_ne_zero
  have hQ : 0 < ‖Q.multiplier‖ := norm_pos_iff.mpr Q.multiplier_ne_zero
  have hDn : Real.log ‖D.multiplier‖ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hD
    (D.norm_multiplier_ne_one_of_section_zero hm s x y hx.1 hy)
  have hQn : Real.log ‖Q.multiplier‖ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hQ
    (Q.norm_multiplier_ne_one_of_section_zero hm t x w hx.2 hw)
  have hnonneg : 0 ≤ Real.log ‖D.multiplier‖ * Real.log ‖Q.multiplier‖ := by
    by_contra h
    have hneg : Real.log ‖D.multiplier‖ * Real.log ‖Q.multiplier‖ < 0 := lt_of_not_ge h
    rcases mul_neg_iff.mp hneg with ⟨hDp,hQn'⟩ | ⟨hDn',hQp⟩
    · have hbal : ‖D.multiplier‖ ^ (- Real.log ‖Q.multiplier‖) *
          ‖Q.multiplier‖ ^ Real.log ‖D.multiplier‖ = 1 := by
        rw [Real.rpow_def_of_pos hD,Real.rpow_def_of_pos hQ,← Real.exp_add]
        have : Real.log ‖D.multiplier‖ * (-Real.log ‖Q.multiplier‖) +
            Real.log ‖Q.multiplier‖ * Real.log ‖D.multiplier‖ = 0 := by ring
        rw [this,Real.exp_zero]
      exact (no_balance_of_sections D Q hcover hm s t x y hx hy
        (- Real.log ‖Q.multiplier‖) (Real.log ‖D.multiplier‖) (neg_pos.mpr hQn') hDp) hbal
    · have hbal : ‖D.multiplier‖ ^ Real.log ‖Q.multiplier‖ *
          ‖Q.multiplier‖ ^ (-Real.log ‖D.multiplier‖) = 1 := by
        rw [Real.rpow_def_of_pos hD,Real.rpow_def_of_pos hQ,← Real.exp_add]
        have : Real.log ‖D.multiplier‖ * Real.log ‖Q.multiplier‖ +
            Real.log ‖Q.multiplier‖ * (-Real.log ‖D.multiplier‖) = 0 := by ring
        rw [this,Real.exp_zero]
      exact (no_balance_of_sections D Q hcover hm s t x y hx hy
        (Real.log ‖Q.multiplier‖) (-Real.log ‖D.multiplier‖) hQp (neg_pos.mpr hDn')) hbal
  exact lt_of_le_of_ne hnonneg (Ne.symm (mul_ne_zero hDn hQn))


/-- The two multiplier norms lie strictly on the same side of one. -/
theorem norm_multipliers_same_side [FiniteDimensional ℂ E]
    (D : IntegralFlatFrames L U z m) (Q : IntegralFlatFrames K U z m)
    (hcover : D.cover = Q.cover) (hm : 0 < m)
    (s : L.sections) (t : K.sections) (hs : s ≠ 0) (ht : t ≠ 0)
    (y w : X) (hy : s.val y = 0) (hw : t.val w = 0) :
    (‖D.multiplier‖ < 1 ∧ ‖Q.multiplier‖ < 1) ∨
      (1 < ‖D.multiplier‖ ∧ 1 < ‖Q.multiplier‖) := by
  have hn : {x | s.val x ≠ 0}.Nonempty := by
    by_contra h
    apply hs
    apply Subtype.ext
    funext x
    by_contra hx
    exact h ⟨x,hx⟩
  obtain ⟨x,hxs,hxt⟩ := (K.dense_nonzero ht).inter_open_nonempty
    {x | s.val x ≠ 0} (L.isOpen_nonzero s) hn
  have h := log_norm_multiplier_mul_pos D Q hcover hm s t x y w ⟨hxs,hxt⟩ hy hw
  rcases mul_pos_iff.mp h with ⟨hD,hQ⟩ | ⟨hD,hQ⟩
  · exact Or.inr ⟨(Real.log_pos_iff (norm_nonneg _)).mp hD,
      (Real.log_pos_iff (norm_nonneg _)).mp hQ⟩
  · exact Or.inl ⟨(Real.log_neg_iff (norm_pos_iff.mpr D.multiplier_ne_zero)).mp hD,
      (Real.log_neg_iff (norm_pos_iff.mpr Q.multiplier_ne_zero)).mp hQ⟩

end ComplexGeometry.LineCocycle.IntegralFlatFrames
