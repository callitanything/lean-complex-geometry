module

public import ComplexGeometry.LineBundle.Section.Power.PairMultiplierCover
public import ComplexGeometry.LineBundle.Section.Power.FlatJacobian

/-!
# The developing map of two flat sections

The local coefficient pairs descend to the multiplier covering. A nowhere
vanishing wedge makes this map locally invertible, and disjoint zero sets
ensure its image avoids the origin.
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

/-- The pair defined on the disjoint union of the multiplier charts. -/
noncomputable def developingChart (i : X) (x : D.cover i) (h : PairMultiplierGroup D Q) : ℂ × ℂ :=
  let Q' := Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem
  (((h.ofTopology.val.1 : ℂ) * D.coefficient s i x),
    ((h.ofTopology.val.2 : ℂ) * Q'.coefficient t i x))

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
set_option backward.isDefEq.respectTransparency false in
/-- The chart formula is continuous, using the discrete multiplier topology. -/
theorem developingChart_continuous (i : X) :
    Continuous (fun p : D.cover i × PairMultiplierGroup D Q ↦ developingChart D Q hcover s t i p.1 p.2) := by
  let Q' := Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem
  have h₁ : Continuous (fun h : PairMultiplierGroup D Q ↦ (h.ofTopology.val.1 : ℂ)) :=
    continuous_of_discreteTopology
  have h₂ : Continuous (fun h : PairMultiplierGroup D Q ↦ (h.ofTopology.val.2 : ℂ)) :=
    continuous_of_discreteTopology
  exact ((h₁.comp continuous_snd).mul ((D.coefficient_contMDiff s i).continuous.comp continuous_fst)).prodMk
    ((h₂.comp continuous_snd).mul ((Q'.coefficient_contMDiff t i).continuous.comp continuous_fst))

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
set_option backward.isDefEq.respectTransparency false in
/-- The chart formula is compatible with the actual gluing relation. -/
theorem developingChart_compatible (i j : X) {x : X}
    (hi : x ∈ D.cover i) (hj : x ∈ D.cover j) (h : PairMultiplierGroup D Q) :
    developingChart D Q hcover s t i ⟨x, hi⟩ ((pairCocycle D Q hcover).transition i j x * h) =
      developingChart D Q hcover s t j ⟨x, hj⟩ h := by
  rw [pairCocycle_transition D Q hcover i j hi hj]
  let Q' := Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem
  let g := pairedFrameTransition D Q hcover i j ⟨x,hi,hj⟩
  change (((g * h.ofTopology).val.1 : ℂ) * D.coefficient s i ⟨x,hi⟩,
    ((g * h.ofTopology).val.2 : ℂ) * Q'.coefficient t i ⟨x,hi⟩) =
    ((h.ofTopology.val.1 : ℂ) * D.coefficient s j ⟨x,hj⟩,
      (h.ofTopology.val.2 : ℂ) * Q'.coefficient t j ⟨x,hj⟩)
  have he := pairedFrameTransition_glue D Q hcover s t i j ⟨x,hi,hj⟩ h.ofTopology
  simpa only [mul_comm g h.ofTopology] using he

/-- The chart formulas as a continuous map on the disjoint union. -/
noncomputable def developingRaw : C((pairCocycle D Q hcover).ChartSpace
    (F := PairMultiplierGroup D Q), ℂ × ℂ) := ⟨
  fun a ↦ developingChart D Q hcover s t a.1 a.2.1 a.2.2,
  continuous_sigma (fun i ↦ developingChart_continuous D Q hcover s t i)⟩

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
set_option backward.isDefEq.respectTransparency false in
/-- The local chart formulas agree on fibres of the gluing map. -/
theorem developingRaw_factors : Function.FactorsThrough (developingRaw D Q hcover s t)
    ((pairCocycle D Q hcover).gluingMap (F := PairMultiplierGroup D Q)) := by
  intro a b hab
  have hr := ((pairCocycle D Q hcover).gluingMap_eq_iff a b).mp hab
  rcases a with ⟨i, ⟨⟨x,hi⟩, h⟩⟩
  rcases b with ⟨j, ⟨⟨y,hj⟩, k⟩⟩
  change x = y ∧ h = (pairCocycle D Q hcover).transition i j y • k at hr
  rcases hr with ⟨rfl, rfl⟩
  exact developingChart_compatible D Q hcover s t i j hi hj k

/-- The developing map descends from the local coordinates and multiplier charts. -/
noncomputable def developingMap : C((pairCocycle D Q hcover).TotalSpace
    (F := PairMultiplierGroup D Q), ℂ × ℂ) :=
  ((pairCocycle D Q hcover).isQuotientMap_gluingMap (F := PairMultiplierGroup D Q)).lift
    (developingRaw D Q hcover s t) (developingRaw_factors D Q hcover s t)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
set_option backward.isDefEq.respectTransparency false in
/-- On each multiplier chart, the developing map is the stated coefficient pair. -/
theorem developingMap_chart (i : X) (x : D.cover i) (h : PairMultiplierGroup D Q) :
    developingMap D Q hcover s t ((pairCocycle D Q hcover).chartLift i (x,h)) =
      developingChart D Q hcover s t i x h := by
  have he := (pairCocycle D Q hcover).isQuotientMap_gluingMap.lift_comp
    (developingRaw D Q hcover s t) (developingRaw_factors D Q hcover s t)
  exact congrArg (fun f : C((pairCocycle D Q hcover).ChartSpace
    (F := PairMultiplierGroup D Q), ℂ × ℂ) ↦ f ⟨i,x,h⟩) he

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
set_option backward.isDefEq.respectTransparency false in
/-- Disjoint zero sets ensure that the developing map avoids the origin. -/
theorem developingMap_ne_zero (hdisj : ∀ x, s.val x ≠ 0 ∨ t.val x ≠ 0)
    (v : (pairCocycle D Q hcover).TotalSpace (F := PairMultiplierGroup D Q)) :
    developingMap D Q hcover s t v ≠ 0 := by
  obtain ⟨⟨i,x,h⟩, hv⟩ := (pairCocycle D Q hcover).gluingMap_surjective v
  change (pairCocycle D Q hcover).chartLift i (x,h) = v at hv
  rw [← hv, developingMap_chart]
  intro hz
  let Q' := Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem
  have h₁ : (h.ofTopology.val.1 : ℂ) * D.coefficient s i x = 0 := congrArg Prod.fst hz
  have h₂ : (h.ofTopology.val.2 : ℂ) * Q'.coefficient t i x = 0 := congrArg Prod.snd hz
  have hs : s.val x.val = 0 := (D.coefficient_eq_zero_iff s i x).mp
    ((mul_eq_zero.mp h₁).resolve_left (Units.ne_zero _))
  have ht : t.val x.val = 0 := (Q'.coefficient_eq_zero_iff t i x).mp
    ((mul_eq_zero.mp h₂).resolve_left (Units.ne_zero _))
  exact (hdisj x.val).elim (fun h ↦ h hs) (fun h ↦ h ht)

set_option backward.isDefEq.respectTransparency false in
/-- Each fixed multiplier chart is a local homeomorphism when the wedge is nowhere zero. -/
theorem developingChart_isLocalHomeomorph (k : Basis (Fin 2) ℂ E)
    (hw : ∀ x, (globalWedge D Q hcover k s t).val x ≠ 0)
    (i : X) (h : PairMultiplierGroup D Q) :
    IsLocalHomeomorph (fun x : D.cover i ↦ developingChart D Q hcover s t i x h) := by
  have hc : IsLocalHomeomorph (localCoordinates D Q hcover s t i) := by
    have hd : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,Fin 2 → ℂ) ∞
        (localCoordinates D Q hcover s t i) := by
      intro x
      exact localCoordinates_isLocalDiffeomorphAt D Q hcover k s t i x (hw x.val)
    exact hd.isLocalHomeomorph
  let e : (Fin 2 → ℂ) ≃ₜ ℂ × ℂ := (Homeomorph.finTwoArrow (X := ℂ)).trans
    ((Homeomorph.mulLeft₀ (h.ofTopology.val.1 : ℂ) (Units.ne_zero _)).prodCongr
      (Homeomorph.mulLeft₀ (h.ofTopology.val.2 : ℂ) (Units.ne_zero _)))
  have he := e.isLocalHomeomorph.comp hc
  convert he using 1
  funext x
  rfl

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
set_option backward.isDefEq.respectTransparency false in
/-- Fixing a multiplier gives an open embedding of a base chart into the covering. -/
theorem chartLift_fixed_isOpenEmbedding (i : X) (h : PairMultiplierGroup D Q) :
    IsOpenEmbedding (fun x : D.cover i ↦ (pairCocycle D Q hcover).chartLift i (x,h)) := by
  let c := pairCocycle D Q hcover
  have hpair : IsOpenEmbedding (fun x : D.cover i ↦ (x,h)) := by
    apply IsOpenEmbedding.of_isEmbedding_isOpenMap (isEmbedding_prodMkLeft h)
    intro V hV
    rw [← Set.prod_singleton]
    exact hV.prod (isOpen_discrete _)
  have hchart : IsOpenEmbedding (c.chartLift (F := PairMultiplierGroup D Q) i) := by
    have hs : IsOpen (c.projection (F := PairMultiplierGroup D Q) ⁻¹' c.U i) :=
      (c.isOpen_U i).preimage c.continuous_projection
    exact hs.isOpenEmbedding_subtypeVal.comp (c.chartHomeomorph i).symm.isOpenEmbedding
  exact hchart.comp hpair

set_option backward.isDefEq.respectTransparency false in
/-- The developing map is a local homeomorphism if its wedge is nowhere zero. -/
theorem developingMap_isLocalHomeomorph (k : Basis (Fin 2) ℂ E)
    (hw : ∀ x, (globalWedge D Q hcover k s t).val x ≠ 0) :
    IsLocalHomeomorph (developingMap D Q hcover s t) := by
  intro v
  obtain ⟨⟨i,x,h⟩, hv⟩ := (pairCocycle D Q hcover).gluingMap_surjective v
  change (pairCocycle D Q hcover).chartLift i (x,h) = v at hv
  subst v
  let f : D.cover i → (pairCocycle D Q hcover).TotalSpace (F := PairMultiplierGroup D Q) :=
    fun x ↦ (pairCocycle D Q hcover).chartLift i (x,h)
  have hf : IsLocalHomeomorph f := (chartLift_fixed_isOpenEmbedding D Q hcover i h).isLocalHomeomorph
  have he : developingMap D Q hcover s t ∘ f = (fun x ↦ developingChart D Q hcover s t i x h) := by
    funext x
    exact developingMap_chart D Q hcover s t i x h
  have hg : IsLocalHomeomorphOn (developingMap D Q hcover s t) (f '' Set.univ) := by
    apply IsLocalHomeomorphOn.of_comp_right (s := Set.univ) (f := f)
    · rw [he]
      exact (developingChart_isLocalHomeomorph D Q hcover s t k hw i h).isLocalHomeomorphOn
    · exact hf.isLocalHomeomorphOn
  exact hg (f x) ⟨x, Set.mem_univ x, rfl⟩

/-- The developing map with codomain the punctured plane. -/
noncomputable def puncturedDevelopingMap (hdisj : ∀ x, s.val x ≠ 0 ∨ t.val x ≠ 0) :
    C((pairCocycle D Q hcover).TotalSpace (F := PairMultiplierGroup D Q),
      {v : ℂ × ℂ // v ≠ 0}) :=
  ⟨fun v ↦ ⟨developingMap D Q hcover s t v, developingMap_ne_zero D Q hcover s t hdisj v⟩,
    (developingMap D Q hcover s t).continuous.subtype_mk _⟩

set_option backward.isDefEq.respectTransparency false in
/-- The punctured developing map is a local homeomorphism. -/
theorem puncturedDevelopingMap_isLocalHomeomorph (hdisj : ∀ x, s.val x ≠ 0 ∨ t.val x ≠ 0)
    (k : Basis (Fin 2) ℂ E) (hw : ∀ x, (globalWedge D Q hcover k s t).val x ≠ 0) :
    IsLocalHomeomorph (puncturedDevelopingMap D Q hcover s t hdisj) := by
  have hinc : IsLocalHomeomorph (Subtype.val : {v : ℂ × ℂ // v ≠ 0} → ℂ × ℂ) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  apply IsLocalHomeomorph.of_comp (g := (Subtype.val : {v : ℂ × ℂ // v ≠ 0} → ℂ × ℂ))
    _ hinc (puncturedDevelopingMap D Q hcover s t hdisj).continuous
  exact developingMap_isLocalHomeomorph D Q hcover s t k hw

end ComplexGeometry.LineCocycle.IntegralFlatFrames
