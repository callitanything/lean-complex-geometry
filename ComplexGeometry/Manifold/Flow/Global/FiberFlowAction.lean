module

public import ComplexGeometry.Manifold.Flow.Global.Basic
public import ComplexGeometry.Topology.Lattice.TranslationPeriods

/-!
# The additive action on a single fiber
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEntireFiberFlow

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {B : Type*} {p : X → B} {V : X → E} {F G : ℂ → X → X} {x : X} {t : ℂ}
  {U : Set B}

variable (hF : IsEntireFiberFlow p V U F) (hx : p x ∈ U)

include hF hx

theorem initial : F 0 x = x := (hF.solution x hx 0).initial

theorem projection (t : ℂ) : p (F t x) = p x := (hF.solution x hx t).projection

theorem mem (t : ℂ) : p (F t x) ∈ U := by rw [hF.projection hx]; exact hx

theorem holomorphic (t : ℂ) :
    ContMDiffAt ((𝓘(ℂ)).prod 𝓘(ℂ,E)) 𝓘(ℂ,E) ∞ (uncurry F) (t,x) :=
  (hF.solution x hx t).holomorphic

theorem trajectory : IsHolomorphicTrajectory V (fun t ↦ F t x) :=
  isHolomorphicTrajectory_iff_forall.mpr fun t ↦ (hF.solution x hx t).trajectory

private theorem undo (t : ℂ) : F (-t) (F t x) = x := by
  rw [hF.add x hx,neg_add_cancel,hF.initial hx]

theorem mem_periods_iff :
    t ∈ translationPeriods (fun z ↦ F z x) ↔ F t x = x := by
  rw [mem_translationPeriods]
  refine ⟨fun h ↦ ?_,fun h z ↦ ?_⟩
  · simpa only [zero_add,hF.initial hx] using h 0
  · exact (hF.add x hx z t).symm.trans (congrArg (F z) h)

theorem sub_mem_periods_iff {s : ℂ} :
    t - s ∈ translationPeriods (fun z ↦ F z x) ↔ F t x = F s x := by
  rw [hF.mem_periods_iff hx]
  constructor
  · intro h
    have he := congrArg (F s) h
    rwa [hF.add x hx,add_sub_cancel] at he
  · intro h
    rw [sub_eq_neg_add,← hF.add x hx,h,hF.undo hx]

theorem periods_translate (s : ℂ) :
    translationPeriods (fun z ↦ F z (F s x)) = translationPeriods (fun z ↦ F z x) := by
  ext t
  rw [hF.mem_periods_iff (hF.mem hx s),hF.add x hx,← hF.sub_mem_periods_iff hx,
    add_sub_cancel_right]

end ComplexGeometry.IsEntireFiberFlow
