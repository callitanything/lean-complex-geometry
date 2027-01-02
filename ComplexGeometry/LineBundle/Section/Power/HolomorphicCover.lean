module

import ComplexGeometry.LineBundle.Section.Power.PuncturedCover
import ComplexGeometry.Manifold.Covering.Lift.LocalLift
import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLift
public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedProjection
import ComplexGeometry.Manifold.Derivative.LocalInverse
public import TauCeti.Geometry.Manifold.Instances.NonzeroVectors
public import ComplexGeometry.LineBundle.Section.Power.DevelopingMap
public import ComplexGeometry.Topology.PuncturedSpace.WeightedHeight

/-! # Holomorphicity of the punctured-plane covering -/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold Module Topology
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology

namespace ComplexGeometry

/-- The inclusion of nonzero vectors is holomorphically locally invertible. -/
theorem nonzeroVal_isLocalDiffeomorph {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [Nontrivial V] :
    IsLocalDiffeomorph 𝓘(ℂ,V) 𝓘(ℂ,V) ∞
      (Subtype.val : {v : V // v ≠ 0} → V) := by
  intro x
  have h := isLocalDiffeomorphAt_chartAt (mem_chart_source V x)
  rw [TauCeti.isOpenEmbedding_val_nonZero.singletonChartedSpace_chartAt_eq] at h
  exact h

end ComplexGeometry

namespace ComplexGeometry.LineCocycle.IntegralFlatFrames

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] {ι κ : Type*}
  {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames L U z m) (Q : IntegralFlatFrames K U z m)
  (hcover : D.cover = Q.cover) (s : L.sections) (t : K.sections)

/-- Multiplying the two coordinates by units is a complex-linear equivalence. -/
noncomputable def multiplierLinearEquiv (g : PairMultiplierGroup D Q) :
    (Fin 2 → ℂ) ≃L[ℂ] ℂ × ℂ :=
  (ContinuousLinearEquiv.finTwoArrow ℂ ℂ).trans
    ((g.ofTopology.val.1.mulLeftLinearEquiv ℂ ℂ).toContinuousLinearEquiv.prodCongr
      (g.ofTopology.val.2.mulLeftLinearEquiv ℂ ℂ).toContinuousLinearEquiv)

set_option backward.isDefEq.respectTransparency false in
/-- Each fixed multiplier chart is holomorphically locally invertible. -/
theorem developingChart_isLocalDiffeomorphAt (k : Basis (Fin 2) ℂ E)
    (hw : ∀ x, (globalWedge D Q hcover k s t).val x ≠ 0)
    (i : X) (g : PairMultiplierGroup D Q) (x : D.cover i) :
    IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞
      (fun x ↦ developingChart D Q hcover s t i x g) x := by
  have h := localCoordinates_isLocalDiffeomorphAt D Q hcover k s t i x (hw x.val)
  have h' := h.comp 𝓘(ℂ,ℂ × ℂ) (ℂ × ℂ)
    ((multiplierLinearEquiv D Q g).toDiffeomorph.isLocalDiffeomorph _)
  convert h' using 1
  funext y
  rfl

/-- The inclusion of the punctured plane is holomorphically locally invertible. -/
theorem puncturedPair_val_isLocalDiffeomorph :
    IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞
      (Subtype.val : PuncturedComplexPair → ℂ × ℂ) :=
  nonzeroVal_isLocalDiffeomorph

set_option backward.isDefEq.respectTransparency false in
/-- The projection from an inverse developing component is locally biholomorphic. -/
theorem componentProjection_isLocalDiffeomorph
    (hdisj : ∀ x, s.val x ≠ 0 ∨ t.val x ≠ 0) (k : Basis (Fin 2) ℂ E)
    (hw : ∀ x, (globalWedge D Q hcover k s t).val x ≠ 0)
    (a : (pairCocycle D Q hcover).TotalSpace (F := PairMultiplierGroup D Q))
    (e : PuncturedComplexPair ≃ₜ connectedComponent a)
    (he : (fun w : connectedComponent a ↦ puncturedDevelopingMap D Q hcover s t hdisj w.val) ∘ e = id) :
    IsLocalDiffeomorph 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞
      (fun v : PuncturedComplexPair ↦ (pairCocycle D Q hcover).projection (e v).val) := by
  intro v
  let c := pairCocycle D Q hcover
  let w := (e v).val
  obtain ⟨⟨i,x,g⟩, hchart⟩ := c.gluingMap_surjective w
  change c.chartLift i (x,g) = w at hchart
  let F : D.cover i → ℂ × ℂ := fun x ↦ developingChart D Q hcover s t i x g
  have hF : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ F x :=
    developingChart_isLocalDiffeomorphAt D Q hcover s t k hw i g x
  have hval : F x = v.val := by
    have hh := congrArg Subtype.val (congrFun he v)
    change developingMap D Q hcover s t w = v.val at hh
    rw [← hchart, developingMap_chart] at hh
    exact hh
  have hinv : hF.localInverse v.val = x := by
    rw [← hval]
    exact hF.localInverse_left_inv hF.localInverse_mem_target
  have h0 := puncturedPair_val_isLocalDiffeomorph v
  have h1 := h0.comp 𝓘(ℂ,E) (D.cover i) (by
    rw [← hval]
    exact hF.localInverse_isLocalDiffeomorphAt)
  have hinc : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (Subtype.val : D.cover i → X) (hF.localInverse v.val) := by
    rw [hinv]
    exact isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := E) (D.cover i) x
  have h2 := h1.comp 𝓘(ℂ,E) X hinc
  apply localDiffeomorphAt_congr_models h2
  let chart : D.cover i → c.TotalSpace (F := PairMultiplierGroup D Q) :=
    fun y ↦ c.chartLift i (y,g)
  let B : Set (c.TotalSpace (F := PairMultiplierGroup D Q)) := chart '' hF.localInverse.target
  have hB : IsOpen B :=
    (chartLift_fixed_isOpenEmbedding D Q hcover i g).isOpenMap _ hF.localInverse.open_target
  have hwB : w ∈ B := ⟨x,hF.localInverse_mem_target,hchart⟩
  have hecont : Continuous (fun z : PuncturedComplexPair ↦ (e z).val) :=
    continuous_subtypeVal.comp e.continuous
  have hnear := hecont.continuousAt.preimage_mem_nhds (hB.mem_nhds hwB)
  filter_upwards [hnear] with z hz
  obtain ⟨y,hy,hyw⟩ := hz
  have hfz : puncturedDevelopingMap D Q hcover s t hdisj (chart y) = z := by
    rw [hyw]
    exact congrFun he z
  have hfy : F y = z.val := by
    have hh := congrArg Subtype.val hfz
    change developingMap D Q hcover s t (c.chartLift i (y,g)) = z.val at hh
    rw [developingMap_chart] at hh
    exact hh
  have hiy : hF.localInverse z.val = y := by
    rw [← hfy]
    exact hF.localInverse_left_inv hy
  change (hF.localInverse z.val).val = c.projection (e z).val
  change chart y = (e z).val at hyw
  rw [hiy, ← hyw]
  exact (c.chartLift_projection i (y,g)).symm

/-- The punctured plane covers the base by a holomorphic local diffeomorphism. -/
theorem exists_puncturedPlane_holomorphic_cover [CompactSpace X] [T2Space X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X]
    (hdisj : ∀ x, s.val x ≠ 0 ∨ t.val x ≠ 0) (hm : 0 < m)
    (hside : (‖D.multiplier‖ < 1 ∧ ‖Q.multiplier‖ < 1) ∨
      (1 < ‖D.multiplier‖ ∧ 1 < ‖Q.multiplier‖))
    (k : Basis (Fin 2) ℂ E) (hw : ∀ x, (globalWedge D Q hcover k s t).val x ≠ 0) :
    ∃ p : PuncturedComplexPair → X, IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ p := by
  obtain ⟨a,e,he,hc,hs⟩ := exists_punctured_covering_component D Q hcover s t hdisj hm hside k hw
  exact ⟨_,hc,hs,componentProjection_isLocalDiffeomorph D Q hcover s t hdisj k hw a e he⟩

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- Transfer the punctured-plane covering to the original complex model. -/
theorem hasPuncturedCover_of_puncturedPlane [Nontrivial E]
    (k : Basis (Fin 2) ℂ E)
    (h : ∃ p : PuncturedComplexPair → X, IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ p) : HasPuncturedCover E X := by
  obtain ⟨p,hc,hs,hd⟩ := h
  let l : E ≃L[ℂ] ℂ × ℂ := k.equivFun.toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.finTwoArrow ℂ ℂ)
  have hn (x : E) : x ≠ 0 ↔ l x ≠ 0 := by
    constructor
    · intro hx he
      exact hx (l.injective (by simpa using he))
    · intro hx he
      apply hx
      rw [he, map_zero]
  let ep : {x : E // x ≠ 0} ≃ₜ PuncturedComplexPair := l.toHomeomorph.subtype hn
  have hv : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (Subtype.val : {x : E // x ≠ 0} → E) := nonzeroVal_isLocalDiffeomorph
  have hcomp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞
      ((Subtype.val : PuncturedComplexPair → ℂ × ℂ) ∘ ep) := by
    intro x
    exact (hv x).comp 𝓘(ℂ,ℂ × ℂ) (ℂ × ℂ) (l.toDiffeomorph.isLocalDiffeomorph _)
  have hep : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ ep :=
    isLocalDiffeomorph_of_lift_models puncturedPair_val_isLocalDiffeomorph hcomp ep.continuous rfl
  refine ⟨p ∘ ep, hc.comp_homeomorph ep, hs.comp ep.surjective, ?_⟩
  intro x
  exact (hep x).comp 𝓘(ℂ,E) X (hd (ep x))

end ComplexGeometry.LineCocycle.IntegralFlatFrames
