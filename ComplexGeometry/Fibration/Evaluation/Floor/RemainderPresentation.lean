module

import ComplexGeometry.Divisor.Weight.WholeFiberPresentation
import ComplexGeometry.Divisor.Weight.WeightedQuotient
public import ComplexGeometry.Fibration.Evaluation.Floor.RemainderWeights
public import ComplexGeometry.Fibration.Evaluation.Floor.FloorRemainder
import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorPullbackFrame
import ComplexGeometry.Divisor.Weight.WeightedPower

/-!
# Component weights of the remaining section
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  [T1Space B] {q : B → ℚ} (ho : IsOpenMap p) (hc : IsClosedMap p) (hs : Surjective p)
  (h : ∀ b, HasFiberRatioAt hp u b (q b)) (k : ℕ)
  {b : B}
  {U : Opens B} {J : Type*} [Fintype J] [Nonempty J] {κ : J → Type*}
  {A : ∀ j, LineCocycle E (fiberTube hp.continuous U) (κ j)}
  {s : ∀ j, (A j).sections} {m a : J → ℕ} {t : HolomorphicFunction ℂ U}

omit [Nonempty J] in
theorem floorDivisor_mul_le_of_presentations
    (hb : b ∈ U) (hU : (U : Set B) ⊆ (chartAt ℂ b).source)
    (ht : ∀ z : U, t z = curveParameter b z.val)
    (hT : Presents A s m (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t)))
    (hu : Presents A s a (L.toOpen (fiberTube hp.continuous U) u))
    (ha : HasTransverseArcs A s) (hm : ∀ j, 0 < m j) :
    ∀ j, (floorDivisor ho hc hs h k b).toNat * m j ≤ k * a j := by
  let Q := (CurveDivisor.line (floorDivisor ho hc hs h k)).pullback hp
  have hP := presents_floorDivisor_pullback ho hc hs h k hb hU ht hT hu hm
  have hu' := hu.pow k
  let g := (show Q.Hom (L.power k) from floorRemainder ho hc hs h k).pullback
    (contMDiff_subtypeVal (U := fiberTube hp.continuous U))
  have he : g.mapSections (Q.toOpen (fiberTube hp.continuous U)
      ((CurveDivisor.line (floorDivisor ho hc hs h k)).pullbackSections hp
        (CurveDivisor.canonicalSection _ (floorDivisor_nonneg ho hc hs h k)))) =
      (L.restrict (fiberTube hp.continuous U)).powSection
        (L.toOpen (fiberTube hp.continuous U) u) k := by
    apply Subtype.ext
    funext x
    exact congrFun (congrArg Subtype.val (floorRemainder_spec ho hc hs h k)) x.val
  exact hP.le_of_dividesSection hu' ha ⟨g, he⟩

omit [Nonempty J] in
theorem presents_floorRemainder
    (hb : b ∈ U) (hU : (U : Set B) ⊆ (chartAt ℂ b).source)
    (ht : ∀ z : U, t z = curveParameter b z.val)
    (hT : Presents A s m (scalarSection (holomorphicPullback (contMDiff_tubeProjection hp U) t)))
    (hu : Presents A s a (L.toOpen (fiberTube hp.continuous U) u))
    (ha : HasTransverseArcs A s) (hm : ∀ j, 0 < m j) :
    Presents A s (remainderWeights m a k (floorDivisor ho hc hs h k b).toNat)
      ((floorRemainderLine ho hc hs h k).toOpen (fiberTube hp.continuous U)
        (floorRemainder ho hc hs h k)) := by
  have hP := presents_floorDivisor_pullback ho hc hs h k hb hU ht hT hu hm
  have hu' := hu.pow k
  have hle := floorDivisor_mul_le_of_presentations ho hc hs h k hb hU ht hT hu ha hm
  have hd := (CurveDivisor.dense_pullback_canonicalSection hp _
    (floorDivisor_nonneg ho hc hs h k) ho).preimage
      (fiberTube hp.continuous U).isOpen.isOpenEmbedding_subtypeVal.isOpenMap
  let Q := (CurveDivisor.line (floorDivisor ho hc hs h k)).pullback hp
  let g := (show Q.Hom (L.power k) from floorRemainder ho hc hs h k).pullback
    (contMDiff_subtypeVal (U := fiberTube hp.continuous U))
  have he : g.mapSections (Q.toOpen (fiberTube hp.continuous U)
      ((CurveDivisor.line (floorDivisor ho hc hs h k)).pullbackSections hp
        (CurveDivisor.canonicalSection _ (floorDivisor_nonneg ho hc hs h k)))) =
      (L.restrict (fiberTube hp.continuous U)).powSection
        (L.toOpen (fiberTube hp.continuous U) u) k := by
    apply Subtype.ext
    funext x
    exact congrFun (congrArg Subtype.val (floorRemainder_spec ho hc hs h k)) x.val
  exact hP.quotient hu' hle hd he

end ComplexGeometry.LineCocycle
