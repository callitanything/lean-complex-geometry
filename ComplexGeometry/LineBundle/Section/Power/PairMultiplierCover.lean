module

public import ComplexGeometry.LineBundle.Section.Power.IntegralFlatFrames
public import ANNS.ChapterI.DiscreteCousin
import ComplexGeometry.Manifold.Canonical.Section.PowerRestriction

/-!
# The multiplier covering of two flat line bundles

The same integral cocycle controls both frame transitions. Their values lie
in a group of diagonal multipliers, and the associated discrete bundle covers
the base. The overlap equation records the direction used for gluing local
coefficients.
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry

/-- Pairs of multipliers with a common integral exponent, up to roots of unity. -/
def commonPowerMultipliers {G : Type*} [CommGroup G] (a b : G) (m : ℕ) : Subgroup (G × G) where
  carrier := {g | ∃ n : ℤ, g.1 ^ m = a ^ ((m : ℤ) * n) ∧
    g.2 ^ m = b ^ ((m : ℤ) * n)}
  one_mem' := by
    refine ⟨0, ?_, ?_⟩ <;> simp
  mul_mem' := by
    rintro x y ⟨i, hi, hi'⟩ ⟨j, hj, hj'⟩
    refine ⟨i + j, ?_, ?_⟩
    · simp [mul_pow, hi, hj, mul_add, zpow_add]
    · simp [mul_pow, hi', hj', mul_add, zpow_add]
  inv_mem' := by
    rintro x ⟨i, hi, hi'⟩
    refine ⟨-i, ?_, ?_⟩
    · simp [inv_pow, hi, zpow_neg]
    · simp [inv_pow, hi', zpow_neg]

end ComplexGeometry

open Filter TopologicalSpace CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
open scoped Manifold Topology

namespace ComplexGeometry.LineCocycle.IntegralFlatFrames

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {ι κ : Type*}
  {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames L U z m) (Q : IntegralFlatFrames K U z m)
  (hcover : D.cover = Q.cover)

set_option backward.isDefEq.respectTransparency false in
/-- The paired frame change belongs to the common-exponent multiplier group. -/
noncomputable def pairedFrameTransition (i j : X) (y : (D.cover i ⊓ D.cover j : Opens X)) :
    commonPowerMultipliers (Units.mk0 D.multiplier D.multiplier_ne_zero)
      (Units.mk0 Q.multiplier Q.multiplier_ne_zero) m := by
  let Q' := Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem
  have hD : frameTransition L D.frame i j y ≠ 0 := by
    rw [frameTransition_apply]
    exact div_ne_zero (D.frame_ne_zero i _) (D.frame_ne_zero j _)
  have hQ : frameTransition K Q'.frame i j y ≠ 0 := by
    rw [frameTransition_apply]
    exact div_ne_zero (Q'.frame_ne_zero i _) (Q'.frame_ne_zero j _)
  refine ⟨(Units.mk0 _ hD, Units.mk0 _ hQ), ?_⟩
  refine ⟨refinedIntegralTransition U D.cover D.refines z i j y, ?_, ?_⟩
  · apply Units.ext
    simpa using D.power_transition i j y
  · apply Units.ext
    simpa [Q', IntegralFlatFrames.refine, refinedIntegralTransition] using Q'.power_transition i j y

set_option backward.isDefEq.respectTransparency false in
/-- The paired frame changes are locally constant on each overlap. -/
theorem pairedFrameTransition_locallyConstant (i j : X) :
    IsLocallyConstant (pairedFrameTransition D Q hcover i j) := by
  let Q' := Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [(D.locally_constant i j).eventually_eq x,
    (Q'.locally_constant i j).eventually_eq x] with y hy hy'
  apply Subtype.ext
  apply Prod.ext <;> apply Units.ext
  · exact hy
  · exact hy'

set_option backward.isDefEq.respectTransparency false in
/-- The two frame changes take the coefficients from the first chart to the second. -/
theorem pairedFrameTransition_coefficient (s : L.sections) (t : K.sections)
    (i j : X) (y : (D.cover i ⊓ D.cover j : Opens X)) :
    let Q' := Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem
    let g := pairedFrameTransition D Q hcover i j y
    ((g.val.1 : ℂ) * D.coefficient s i (Opens.inclusion inf_le_left y),
      (g.val.2 : ℂ) * Q'.coefficient t i (Opens.inclusion inf_le_left y)) =
    (D.coefficient s j (Opens.inclusion inf_le_right y),
      Q'.coefficient t j (Opens.inclusion inf_le_right y)) := by
  dsimp only
  apply Prod.ext
  · exact (D.coefficient_change s i j y).symm
  · exact ((Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem).coefficient_change t i j y).symm

set_option backward.isDefEq.respectTransparency false in
/-- Bundle coordinates and local coefficients produce the same pair on overlaps. -/
theorem pairedFrameTransition_glue (s : L.sections) (t : K.sections)
    (i j : X) (y : (D.cover i ⊓ D.cover j : Opens X))
    (h : commonPowerMultipliers (Units.mk0 D.multiplier D.multiplier_ne_zero)
      (Units.mk0 Q.multiplier Q.multiplier_ne_zero) m) :
    let Q' := Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem
    let g := pairedFrameTransition D Q hcover i j y
    ((((h * g).val.1 : ℂ) * D.coefficient s i (Opens.inclusion inf_le_left y)),
      (((h * g).val.2 : ℂ) * Q'.coefficient t i (Opens.inclusion inf_le_left y))) =
    (((h.val.1 : ℂ) * D.coefficient s j (Opens.inclusion inf_le_right y)),
      ((h.val.2 : ℂ) * Q'.coefficient t j (Opens.inclusion inf_le_right y))) := by
  have he := congrArg (fun p : ℂ × ℂ ↦ ((h.val.1 : ℂ) * p.1, (h.val.2 : ℂ) * p.2))
    (pairedFrameTransition_coefficient D Q hcover s t i j y)
  simpa only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, Units.val_mul, mul_assoc] using he

/-- The diagonal multiplier group, equipped with its discrete topology. -/
abbrev PairMultiplierGroup := ANNS.CousinData.DiscreteCopy
  (commonPowerMultipliers (Units.mk0 D.multiplier D.multiplier_ne_zero)
    (Units.mk0 Q.multiplier Q.multiplier_ne_zero) m)

set_option backward.isDefEq.respectTransparency false in
/-- The two families of frame changes form a discrete Cousin cocycle. -/
noncomputable def pairCocycle : ANNS.CousinData.Cocycle X X (PairMultiplierGroup D Q) := by
  classical
  exact {
    U i := D.cover i
    isOpen_U i := (D.cover i).isOpen
    cover x := ⟨x, D.mem x⟩
    transition i j x := if hx : x ∈ (D.cover i ⊓ D.cover j : Opens X) then
      WithTopology.toTopology ⊥ (pairedFrameTransition D Q hcover i j ⟨x, hx.1, hx.2⟩)
      else 1
    continuousOn_transition i j := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have hc : IsLocallyConstant (fun y : (D.cover i ⊓ D.cover j : Opens X) ↦
          pairedFrameTransition D Q hcover i j ⟨y.val, y.property.1, y.property.2⟩) :=
        pairedFrameTransition_locallyConstant D Q hcover i j
      have he : (fun y : (D.cover i ⊓ D.cover j : Opens X) ↦
          if hx : y.val ∈ (D.cover i ⊓ D.cover j : Opens X) then
            WithTopology.toTopology ⊥ (pairedFrameTransition D Q hcover i j ⟨y.val, hx.1, hx.2⟩)
          else 1) = fun y ↦ WithTopology.toTopology ⊥
            (pairedFrameTransition D Q hcover i j ⟨y.val, y.property.1, y.property.2⟩) := by
        funext y
        simp only [dite_eq_left y.property]
      change Continuous (fun y : (D.cover i ⊓ D.cover j : Opens X) ↦
        if hx : y.val ∈ (D.cover i ⊓ D.cover j : Opens X) then
          WithTopology.toTopology ⊥ (pairedFrameTransition D Q hcover i j ⟨y.val, hx.1, hx.2⟩)
        else 1)
      rw [he]
      exact (hc.comp _).continuous
    cocycle i j k x hi hj hk := by
      simp only [dite_eq_left (show x ∈ (D.cover i ⊓ D.cover j : Opens X) from ⟨hi,hj⟩),
        dite_eq_left (show x ∈ (D.cover j ⊓ D.cover k : Opens X) from ⟨hj,hk⟩),
        dite_eq_left (show x ∈ (D.cover i ⊓ D.cover k : Opens X) from ⟨hi,hk⟩)]
      apply WithTopology.ext
      change (pairedFrameTransition D Q hcover i j ⟨x, hi, hj⟩) *
        (pairedFrameTransition D Q hcover j k ⟨x, hj, hk⟩) =
        pairedFrameTransition D Q hcover i k ⟨x, hi, hk⟩
      apply Subtype.ext
      apply Prod.ext <;> apply Units.ext
      all_goals
        simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, Units.val_mul, pairedFrameTransition, Units.val_mk0,
          frameTransition_apply]
        field_simp [D.frame_ne_zero, (Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem).frame_ne_zero]
  }

/-- On an overlap, the transition converts the second chart to the first. -/
theorem pairCocycle_transition (i j : X) {x : X}
    (hi : x ∈ D.cover i) (hj : x ∈ D.cover j) :
    (pairCocycle D Q hcover).transition i j x =
      WithTopology.toTopology ⊥ (pairedFrameTransition D Q hcover i j ⟨x, hi, hj⟩) := by
  simp [pairCocycle, hi, hj]

/-- The discrete multiplier bundle is a covering of the original space. -/
theorem pairCocycle_isCoveringMap :
    IsCoveringMap ((pairCocycle D Q hcover).projection (F := PairMultiplierGroup D Q)) :=
  (pairCocycle D Q hcover).isCoveringMap_projection

/-- Any connected component of the multiplier bundle still covers the base. -/
theorem pairCocycle_component_covering [ConnectedSpace X] [LocallyPathConnectedSpace X]
    (a : (pairCocycle D Q hcover).TotalSpace (F := PairMultiplierGroup D Q)) :
    IsCoveringMap (fun w : connectedComponent a ↦ (pairCocycle D Q hcover).projection
      (F := PairMultiplierGroup D Q) w.1) ∧
      Function.Surjective (fun w : connectedComponent a ↦ (pairCocycle D Q hcover).projection
        (F := PairMultiplierGroup D Q) w.1) ∧ ConnectedSpace (connectedComponent a) :=
  ANNS.ConnectedCovering.lemma_7_28 (pairCocycle_isCoveringMap D Q hcover) a

end ComplexGeometry.LineCocycle.IntegralFlatFrames
