module

public import ComplexGeometry.LineBundle.Log.Basic
import ComplexGeometry.LineBundle.Chern.Exponent
public import ComplexGeometry.LineBundle.Chern.Basic
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.LineBundle.Chern.Operations

/-!
# Vanishing of the integral class and holomorphic logarithms of transitions

The obstruction to an additive holomorphic lift on a refinement is the
integral exponential class. A common tensor exponent makes the obstruction
vanish on compact complex manifolds with zero second Betti number.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory ANNS ANNS.ChapterII
open OrderedCech OrderedCech.TopologicalComparison OrderedCech.TopologicalComparison.SingularEdge
open OrderedCech.Comparison
open ANNS.Integral.CechSimplicial ANNS.Integral.FirstQuadrant
open scoped Simplicial Classical

namespace ComplexGeometry.LineCocycle

universe v

open ANNS.LineClass

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] (L : LineCocycle E M ι)
variable [T2Space M] [ParacompactSpace M]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem LogAtlas.firstChern_eq_zero {A : LineCocycle E M ι} (c : A.LogAtlas) :
    A.firstChern = 0 := by
  let D : ANNS.CousinData.Cocycle M (TopCat.of M) ℂˣ := A.centered.continuousCocycle
  let U := ANNS.ChapterII.ContinuousAtlas.opens D
  let r : Refinement U c.U := ⟨id, c.le⟩
  let g := pull (ExponentialSequence.units (TopCat.of M)).obj r 1
    (ANNS.ChapterII.ContinuousAtlas.edges D)
  have hg : d (ExponentialSequence.units (TopCat.of M)) c.U 1 g = 0 := by
    dsimp only [g]
    rw [d_pull, ANNS.ChapterII.ContinuousAtlas.closed, map_zero]
  let f : OrderedCech.Comparison.A (ExponentialSequence.scalars (TopCat.of M)) c.U 1 := fun t ↦
    ⟨fun x ↦ c.log (t 0) (t 1) x.val,
      (c.regular _ _).continuousOn.comp_continuous continuous_subtypeVal
        (fun x ↦ ⟨x.property 0, x.property 1⟩)⟩
  have hf : cm c.U (ExponentialSequence.exponential (TopCat.of M)) 1 f = g := by
    funext t
    apply Subtype.ext
    funext x
    change Additive.ofMul (Exp (c.log (t 0) (t 1) x.val)) =
      Additive.ofMul (D.transition (t 0) (t 1) x.val)
    apply congrArg Additive.ofMul
    apply Units.ext
    rw [c.exp _ _ _ (x.property 0) (x.property 1)]
    exact (A.centered.continuousCocycle_val (c.le _ (x.property 0))
      (c.le _ (x.property 1))).symm
  obtain ⟨z, hz, hlog, hclass⟩ := ExponentialSequence.firstChern_log c.iSup_eq_top g hg f hf
  have hz0 : z = 0 := by
    funext t
    apply Subtype.ext
    funext x
    obtain ⟨i,j,k,rfl⟩ : ∃ i j k, t = ![i,j,k] :=
      ⟨t 0, t 1, t 2, by funext l; fin_cases l <;> rfl⟩
    let W := meet (X := TopCat.of M) c.U ![i,j,k]
    have hi : W ≤ c.U i := fun _ hx ↦ hx 0
    have hj : W ≤ c.U j := fun _ hx ↦ hx 1
    have hk : W ≤ c.U k := fun _ hx ↦ hx 2
    have hv := congrArg (fun q ↦ (q ![i,j,k]).val x) hlog
    have hd := congrArg (fun q : (ExponentialSequence.continuousValues (TopCat.of M) ℂ).group W ↦ q.val x)
      (OrderedCech.delta_one _ _ f i j k hi hj hk)
    simp only [Pi.zero_apply]
    have hh : ((0 : (locallyConstant (TopCat.of M) ℤ).group W).val x) = 0 := rfl
    rw [hh]
    apply (Int.cast_injective : Function.Injective (fun q : ℤ ↦ (q : ℂ)))
    simp only [Int.cast_zero]
    change ((z ![i,j,k]).val x : ℂ) = 0
    change ((z ![i,j,k]).val x : ℂ) = _ at hv
    change (d (ExponentialSequence.scalars (TopCat.of M)) c.U 1 f ![i,j,k]).val x = _ at hd
    rw [hv, hd]
    change c.log j k x - c.log i k x + c.log i j x = 0
    have ha := c.add i j k x (hi x.property) (hj x.property) (hk x.property)
    linear_combination ha
  have hc0 : cl z hz = 0 := by
    subst z
    exact (cl_zero_iff _ _).mpr ⟨0, by simp⟩
  unfold LineCocycle.firstChern ANNS.ChapterII.ContinuousAtlas.singularChern
  change SingularEdge.sheafMap (TopCat.of M) ℤ 2
    (ExponentialSequence.firstChern (ANNS.ChapterII.ContinuousAtlas.total D)
      (ANNS.ChapterII.ContinuousAtlas.edges D) (ANNS.ChapterII.ContinuousAtlas.closed D)) = 0
  have hr := ExponentialSequence.firstChern_refine (ANNS.ChapterII.ContinuousAtlas.total D)
    c.iSup_eq_top r (ANNS.ChapterII.ContinuousAtlas.edges D) (ANNS.ChapterII.ContinuousAtlas.closed D)
  change ExponentialSequence.firstChern c.iSup_eq_top g hg = _ at hr
  rw [← hr, ← hclass, hc0, map_zero, map_zero]

theorem nonempty_logAtlas_iff_firstChern_eq_zero : Nonempty L.LogAtlas ↔ L.firstChern = 0 := by
  constructor
  · rintro ⟨c⟩
    exact c.firstChern_eq_zero
  · intro hz
    exact ((firstChern_eq_zero_iff L).mp hz).nonempty_logAtlas

theorem nonempty_logAtlas_iff : Nonempty L.LogAtlas ↔ L.IsContinuouslyTrivial := by
  rw [L.nonempty_logAtlas_iff_firstChern_eq_zero, firstChern_eq_zero_iff]

theorem nonempty_logAtlas_power_card_torsion [Module.Finite ℤ (FirstHomology M)]
    (hb : bettiNumber M 2 = 0) :
    Nonempty (L.power (Nat.card (Submodule.torsion ℤ (FirstHomology M)) : ℤ)).LogAtlas := by
  exact (L.isContinuouslyTrivial_power_card_torsion hb).nonempty_logAtlas

theorem exists_uniform_logAtlas_power
    (E : Type*) (M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
    [CompactSpace M] (hb : bettiNumber M 2 = 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ {κ : Type v} (K : LineCocycle E M κ), Nonempty (K.power n).LogAtlas := by
  obtain ⟨n, hn, h⟩ := exists_uniform_continuouslyTrivial_power E M hb
  exact ⟨n, hn, fun K ↦ (h K).nonempty_logAtlas⟩

end ComplexGeometry.LineCocycle
