module

public import ComplexGeometry.Curve.Chern.PointLogCover
public import ComplexGeometry.Topology.Winding.Basic
public import ComplexGeometry.LineBundle.Chern.Basic

/-!
# Čech representative of the integral class of a point

Take normalized logarithms of the transition functions on a refinement.
Their coboundary agrees with that of the integer sheet differences, even
though the latter may jump at a pointwise branch cut.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII
open OrderedCech OrderedCech.TopologicalComparison OrderedCech.TopologicalComparison.SingularEdge
open OrderedCech.Comparison
open ANNS.Integral.CechSimplicial ANNS.Integral.FirstQuadrant
open scoped Simplicial Classical

namespace ComplexGeometry.CurveDivisor.PointLogCover

open scoped ContDiff Manifold
open Singular.Winding

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [T2Space B]
  [IsManifold 𝓘(ℂ) ∞ B]
variable {b : B} (c : PointLogCover b)

/-- Sheet of a branch on its overlap with the central patch. -/
def branchIndex (i x : B) : ℤ :=
  if i = b then 0 else sheet (curveParameter b x) (c.branch i x)

/-- Ordered difference from the pointwise logarithm, with zero on the diagonal. -/
def sheetDifference (i j x : B) : ℤ :=
  if i = b then c.branchIndex j x else if j = b then -c.branchIndex i x else 0

omit [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] in
theorem cast_sheetDifference {i j x : B} (hi : x ∈ c.U i) (hj : x ∈ c.U j) :
    (c.sheetDifference i j x : ℂ) = c.transitionLog i j x -
      (if i = b then reference (curveParameter b x) else 0) +
      (if j = b then reference (curveParameter b x) else 0) := by
  by_cases hi0 : i = b
  · subst i
    by_cases hj0 : j = b
    · subst j
      simp [sheetDifference, branchIndex, transitionLog, c.center]
    · have he := cast_sheet (c.exp j hj0 x hi hj)
      simp [sheetDifference, branchIndex, transitionLog, hj0, he]
  · by_cases hj0 : j = b
    · subst j
      have he := cast_sheet (c.exp i hi0 x hj hi)
      simp [sheetDifference, branchIndex, transitionLog, hi0, he]
      ring
    · simp [sheetDifference, transitionLog, hi0, hj0]

theorem firstChern_log [ParacompactSpace B] :
    ∃ (z : A (GX (TopCat.of B) ℤ) c.U 2) (hz : d (GX (TopCat.of B) ℤ) c.U 2 z = 0),
      (∀ (t : Fin 3 → B) (x : meet (X := TopCat.of B) c.U t),
        c.sheetDifference (t 1) (t 2) x - c.sheetDifference (t 0) (t 2) x +
          c.sheetDifference (t 0) (t 1) x = (z t).val x) ∧
      (line (point b)).firstChern =
        toSingular (X := TopCat.of B) c.iSup_eq_top ℤ 2 (cl z hz) := by
  let D : ANNS.CousinData.Cocycle B (TopCat.of B) ℂˣ := (line (point b)).continuousCocycle
  let U := ANNS.ChapterII.ContinuousAtlas.opens D
  let r : Refinement U c.U := ⟨id, c.le⟩
  let g := pull (ExponentialSequence.units (TopCat.of B)).obj r 1
    (ANNS.ChapterII.ContinuousAtlas.edges D)
  have hg : d (ExponentialSequence.units (TopCat.of B)) c.U 1 g = 0 := by
    dsimp only [g]
    rw [d_pull, ANNS.ChapterII.ContinuousAtlas.closed, map_zero]
  let f : A (ExponentialSequence.scalars (TopCat.of B)) c.U 1 := fun t ↦
    ⟨fun x ↦ c.transitionLog (t 0) (t 1) x.val,
      (c.continuousOn_transitionLog _ _).comp_continuous continuous_subtypeVal
        (fun x ↦ ⟨x.property 0, x.property 1⟩)⟩
  have hf : cm c.U (ExponentialSequence.exponential (TopCat.of B)) 1 f = g := by
    funext t
    apply Subtype.ext
    funext x
    change Additive.ofMul (ANNS.LineClass.Exp (c.transitionLog (t 0) (t 1) x.val)) =
      Additive.ofMul (D.transition (t 0) (t 1) x.val)
    exact congrArg Additive.ofMul (c.exp_transitionLog (x.property 0) (x.property 1))
  obtain ⟨z, hz, hlog, hclass⟩ := ExponentialSequence.firstChern_log c.iSup_eq_top g hg f hf
  refine ⟨z, hz, ?_, ?_⟩
  · intro t x
    obtain ⟨i,j,k,rfl⟩ : ∃ i j k, t = ![i,j,k] :=
      ⟨t 0, t 1, t 2, by funext l; fin_cases l <;> rfl⟩
    let W := meet (X := TopCat.of B) c.U ![i,j,k]
    have hi : W ≤ c.U i := fun _ hx ↦ hx 0
    have hj : W ≤ c.U j := fun _ hx ↦ hx 1
    have hk : W ≤ c.U k := fun _ hx ↦ hx 2
    have hv := congrArg (fun q ↦ (q ![i,j,k]).val x) hlog
    have hd := congrArg (fun q : (ExponentialSequence.continuousValues (TopCat.of B) ℂ).group W ↦ q.val x)
      (OrderedCech.delta_one _ _ f i j k hi hj hk)
    apply (Int.cast_injective : Function.Injective (fun q : ℤ ↦ (q : ℂ)))
    simp only [Int.cast_sub, Int.cast_add]
    change (c.sheetDifference j k x : ℂ) - (c.sheetDifference i k x : ℂ) +
      (c.sheetDifference i j x : ℂ) = ((z ![i,j,k]).val x : ℂ)
    rw [c.cast_sheetDifference (hj x.property) (hk x.property),
      c.cast_sheetDifference (hi x.property) (hk x.property),
      c.cast_sheetDifference (hi x.property) (hj x.property)]
    change ((z ![i,j,k]).val x : ℂ) = _ at hv
    change (d (ExponentialSequence.scalars (TopCat.of B)) c.U 1 f ![i,j,k]).val x = _ at hd
    rw [hv, hd]
    change _ = c.transitionLog j k x - c.transitionLog i k x + c.transitionLog i j x
    ring
  · rw [LineCocycle.firstChern_eq_singularChern]
    change SingularEdge.sheafMap (TopCat.of B) ℤ 2 (ANNS.ChapterII.ContinuousAtlas.chern D) = _
    change SingularEdge.sheafMap (TopCat.of B) ℤ 2
      (ExponentialSequence.firstChern (ANNS.ChapterII.ContinuousAtlas.total D)
        (ANNS.ChapterII.ContinuousAtlas.edges D) (ANNS.ChapterII.ContinuousAtlas.closed D)) = _
    have hr := ExponentialSequence.firstChern_refine (ANNS.ChapterII.ContinuousAtlas.total D)
      c.iSup_eq_top r (ANNS.ChapterII.ContinuousAtlas.edges D) (ANNS.ChapterII.ContinuousAtlas.closed D)
    change ExponentialSequence.firstChern c.iSup_eq_top g hg = _ at hr
    rw [← hr, ← hclass, SingularEdge.sheafMap_kappa]

end ComplexGeometry.CurveDivisor.PointLogCover
