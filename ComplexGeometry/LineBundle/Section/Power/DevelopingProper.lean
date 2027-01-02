module

public import ComplexGeometry.LineBundle.Section.Power.DevelopingMap
import ComplexGeometry.LineBundle.Section.Power.MultiplierAction
import ComplexGeometry.Topology.Covering.ProperDeveloping
import ComplexGeometry.Topology.Map.LocalHomeomorphism.ProperCover
import ComplexGeometry.Topology.Covering.Quotient.CoverSeparation
public import ComplexGeometry.Topology.PuncturedSpace.WeightedHeight

/-!
# Properness of the developing map

The discrete multiplier action and compactness of the base imply properness.
A nowhere vanishing differential wedge then makes the developing map a covering.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold Module Topology
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology

namespace ComplexGeometry.LineCocycle.IntegralFlatFrames

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] {ι κ : Type*}
  {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames L U z m) (Q : IntegralFlatFrames K U z m)
  (hcover : D.cover = Q.cover) (s : L.sections) (t : K.sections)

/-- The discrete copy acts on the punctured plane by its underlying multiplier. -/
instance pairMultiplierGroup_action : MulAction (PairMultiplierGroup D Q) PuncturedComplexPair where
  smul g v := scaleComplexPair g.ofTopology.val v
  one_smul v := by
    change scaleComplexPair (1 : PairMultiplierGroup D Q).ofTopology.val v = v
    have hh : (1 : PairMultiplierGroup D Q).ofTopology = 1 :=
      (ANNS.CousinData.discreteGroupEquiv _).map_one
    rw [hh]
    apply Subtype.ext
    simp [scaleComplexPair]
  mul_smul g h v := by
    change scaleComplexPair (g * h).ofTopology.val v =
      scaleComplexPair g.ofTopology.val (scaleComplexPair h.ofTopology.val v)
    have hh : (g * h).ofTopology = g.ofTopology * h.ofTopology :=
      (ANNS.CousinData.discreteGroupEquiv _).map_mul g h
    rw [hh]
    apply Subtype.ext
    simp [scaleComplexPair, mul_assoc]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- The discrete copy has the same proper discontinuity as the multiplier group. -/
theorem pairMultiplierGroup_proper (hm : 0 < m)
    (hside : (‖D.multiplier‖ < 1 ∧ ‖Q.multiplier‖ < 1) ∨
      (1 < ‖D.multiplier‖ ∧ 1 < ‖Q.multiplier‖)) :
    ProperlyDiscontinuousSMul (PairMultiplierGroup D Q) PuncturedComplexPair := by
  let a := Units.mk0 D.multiplier D.multiplier_ne_zero
  let b := Units.mk0 Q.multiplier Q.multiplier_ne_zero
  let H := commonPowerMultipliers a b m
  let : ProperlyDiscontinuousSMul H PuncturedComplexPair :=
    commonPowerMultipliers_properlyDiscontinuous a b hm hside
  refine ⟨?_⟩
  intro A B hA hB
  have hf : {g : H | ((g • ·) '' A ∩ B).Nonempty}.Finite :=
    finite_disjoint_inter_image hA hB
  have hi : Function.Injective (fun g : PairMultiplierGroup D Q ↦ g.ofTopology) :=
    (ANNS.CousinData.discreteGroupEquiv H).injective
  exact hf.preimage hi.injOn

/-- The zero-free coefficient pair in a base chart. -/
noncomputable def puncturedChart (hdisj : ∀ x, s.val x ≠ 0 ∨ t.val x ≠ 0)
    (i : X) (x : D.cover i) : PuncturedComplexPair :=
  ⟨developingChart D Q hcover s t i x 1, by
    have h := developingMap_ne_zero D Q hcover s t hdisj
      ((pairCocycle D Q hcover).chartLift i (x,1))
    rwa [developingMap_chart] at h⟩

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
set_option backward.isDefEq.respectTransparency false in
/-- The punctured chart is continuous. -/
theorem puncturedChart_continuous (hdisj : ∀ x, s.val x ≠ 0 ∨ t.val x ≠ 0) (i : X) :
    Continuous (puncturedChart D Q hcover s t hdisj i) := by
  have hp : Continuous (fun x : D.cover i ↦ (x, (1 : PairMultiplierGroup D Q))) :=
    continuous_id.prodMk continuous_const
  have hc := (developingChart_continuous D Q hcover s t i).comp hp
  exact hc.subtype_mk _

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
set_option backward.isDefEq.respectTransparency false in
/-- On each covering chart, the developing map is the multiplier acting on the base chart. -/
theorem puncturedDevelopingMap_chart_smul (hdisj : ∀ x, s.val x ≠ 0 ∨ t.val x ≠ 0)
    (i : X) (x : D.cover i) (g : PairMultiplierGroup D Q) :
    puncturedDevelopingMap D Q hcover s t hdisj ((pairCocycle D Q hcover).chartLift i (x,g)) =
      g • puncturedChart D Q hcover s t hdisj i x := by
  apply Subtype.ext
  change developingMap D Q hcover s t ((pairCocycle D Q hcover).chartLift i (x,g)) = _
  rw [developingMap_chart]
  change developingChart D Q hcover s t i x g =
    (scaleComplexPair g.ofTopology.val (puncturedChart D Q hcover s t hdisj i x)).val
  have hh : (1 : PairMultiplierGroup D Q).ofTopology = 1 :=
    (ANNS.CousinData.discreteGroupEquiv _).map_one
  simp [developingChart, puncturedChart, scaleComplexPair, hh]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- The punctured developing map is proper when the two multipliers scale together. -/
theorem puncturedDevelopingMap_isProperMap [CompactSpace X] [T2Space X]
    (hdisj : ∀ x, s.val x ≠ 0 ∨ t.val x ≠ 0) (hm : 0 < m)
    (hside : (‖D.multiplier‖ < 1 ∧ ‖Q.multiplier‖ < 1) ∨
      (1 < ‖D.multiplier‖ ∧ 1 < ‖Q.multiplier‖)) :
    IsProperMap (puncturedDevelopingMap D Q hcover s t hdisj) := by
  let : ProperlyDiscontinuousSMul (PairMultiplierGroup D Q) PuncturedComplexPair :=
    pairMultiplierGroup_proper D Q hm hside
  apply ANNS.CousinData.Cocycle.proper_of_compact_base (pairCocycle D Q hcover)
    (puncturedChart D Q hcover s t hdisj)
  · exact puncturedChart_continuous D Q hcover s t hdisj
  · exact puncturedDevelopingMap_chart_smul D Q hcover s t hdisj

/-- The punctured developing map is a covering under the scaling and wedge conditions. -/
theorem puncturedDevelopingMap_isCoveringMap [CompactSpace X] [T2Space X]
    (hdisj : ∀ x, s.val x ≠ 0 ∨ t.val x ≠ 0) (hm : 0 < m)
    (hside : (‖D.multiplier‖ < 1 ∧ ‖Q.multiplier‖ < 1) ∨
      (1 < ‖D.multiplier‖ ∧ 1 < ‖Q.multiplier‖))
    (k : Basis (Fin 2) ℂ E) (hw : ∀ x, (globalWedge D Q hcover k s t).val x ≠ 0) :
    IsCoveringMap (puncturedDevelopingMap D Q hcover s t hdisj) := by
  let : T2Space ((pairCocycle D Q hcover).TotalSpace (F := PairMultiplierGroup D Q)) :=
    t2Space_of_coveringMap (pairCocycle_isCoveringMap D Q hcover)
  exact isCoveringMap_of_proper_localHomeomorph
    (puncturedDevelopingMap_isProperMap D Q hcover s t hdisj hm hside)
    (puncturedDevelopingMap_isLocalHomeomorph D Q hcover s t hdisj k hw)

end ComplexGeometry.LineCocycle.IntegralFlatFrames
