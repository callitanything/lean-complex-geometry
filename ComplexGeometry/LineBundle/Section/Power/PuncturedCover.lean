module

import ComplexGeometry.LineBundle.Section.Power.DevelopingProper
import ComplexGeometry.Topology.Covering.Components.SimplyConnectedBase
import ComplexGeometry.Topology.PuncturedSpace.SimplyConnected
public import ComplexGeometry.LineBundle.Section.Power.DevelopingMap
public import ComplexGeometry.Topology.PuncturedSpace.WeightedHeight

/-! # A punctured-plane covering from two flat sections -/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold Module Topology
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology

namespace ComplexGeometry.LineCocycle.IntegralFlatFrames

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [LocallyPathConnectedSpace X] {ι κ : Type*}
  {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames L U z m) (Q : IntegralFlatFrames K U z m)
  (hcover : D.cover = Q.cover) (s : L.sections) (t : K.sections)

/-- A component of the multiplier covering is identified with the punctured plane. -/
theorem exists_punctured_covering_component
    (hdisj : ∀ x, s.val x ≠ 0 ∨ t.val x ≠ 0) (hm : 0 < m)
    (hside : (‖D.multiplier‖ < 1 ∧ ‖Q.multiplier‖ < 1) ∨
      (1 < ‖D.multiplier‖ ∧ 1 < ‖Q.multiplier‖))
    (k : Basis (Fin 2) ℂ E) (hw : ∀ x, (globalWedge D Q hcover k s t).val x ≠ 0) :
    ∃ (a : (pairCocycle D Q hcover).TotalSpace (F := PairMultiplierGroup D Q))
      (e : PuncturedComplexPair ≃ₜ connectedComponent a),
      (fun x : connectedComponent a ↦ puncturedDevelopingMap D Q hcover s t hdisj x.val) ∘ e = id ∧
      IsCoveringMap ((fun x : connectedComponent a ↦ (pairCocycle D Q hcover).projection x.val) ∘ e) ∧
      Surjective ((fun x : connectedComponent a ↦ (pairCocycle D Q hcover).projection x.val) ∘ e) := by
  let : SimplyConnectedSpace PuncturedComplexPair :=
    simplyConnectedSpace_punctured (E := ℂ × ℂ) (by simp [finrank_prod])
  let : LocallyPathConnectedSpace PuncturedComplexPair :=
    isOpen_compl_singleton.locallyPathConnectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let a := (pairCocycle D Q hcover).chartLift (F := PairMultiplierGroup D Q) x
    (⟨x,D.mem x⟩,(1 : PairMultiplierGroup D Q))
  obtain ⟨e, he, hc, hs⟩ := exists_covering_from_common_source
    (pairCocycle_isCoveringMap D Q hcover)
    (puncturedDevelopingMap_isCoveringMap D Q hcover s t hdisj hm hside k hw) a
  exact ⟨a,e,he,hc,hs⟩

end ComplexGeometry.LineCocycle.IntegralFlatFrames
