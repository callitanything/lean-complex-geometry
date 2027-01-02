module

import ComplexGeometry.Surface.Intersection.Twisted.Evaluation
public import Mathlib.Topology.VectorBundle.Constructions
public import ComplexGeometry.Surface.Intersection.Twisted.Area
public import ComplexGeometry.Surface.Intersection.Twisted.Cutoff

/-!
# Continuity on total spaces for the two evaluation maps
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

variable {X ι : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (L : LineCocycle E X ι)
open Bundle TopologicalSpace

open scoped Bundle

omit [FiniteDimensional ℂ E] in
theorem continuous_scaling {s : X → ℂ} (hs : InCore L.bundleCore s) :
    Continuous fun v : TotalSpace E (vectorCore L).Fiber ↦
      TotalSpace.mk' E (E := TangentSpace 𝓘(ℂ,E)) v.proj (s v.proj • v.snd) := by
  refine continuous_iff_continuousAt.mpr fun v ↦ (FiberBundle.continuousAt_totalSpace E _).mpr ?_
  have hp := (FiberBundle.continuousAt_totalSpace E id).mp (continuousAt_id (x := v))
  refine ⟨hp.1,?_⟩
  apply (((hs v.proj).comp hp.1).smul hp.2).congr
  filter_upwards [hp.1 (((vectorCore L).isOpen_baseSet v.proj).mem_nhds
    ((vectorCore L).mem_baseSet_at v.proj))] with w hw
  exact (frame_apply L v.proj w.proj hw (s w.proj) w.snd).symm

abbrev twoLines := L.bundleCore.Fiber ×ᵇ (otherLine L).bundleCore.Fiber

abbrev coeff {x : X} (z : twoLines L x) : ℂ × ℂ := z

theorem continuous_sum {V W : X → E} (hv : InCore (vectorCore L) V)
    (hw : InCore (vectorCore (otherLine L)) W) :
    Continuous fun v : TotalSpace (ℂ × ℂ) (twoLines L) ↦
      TotalSpace.mk' E (E := TangentSpace 𝓘(ℂ,E)) v.proj
        ((coeff L v.snd).1 • V v.proj + (coeff L v.snd).2 • W v.proj) := by
  refine continuous_iff_continuousAt.mpr fun v ↦ (FiberBundle.continuousAt_totalSpace E _).mpr ?_
  have hp := (FiberBundle.continuousAt_totalSpace (ℂ × ℂ) id).mp (continuousAt_id (x := v))
  refine ⟨hp.1,?_⟩
  apply ((hp.2.fst.smul ((hv v.proj).comp hp.1)).add
    (hp.2.snd.smul ((hw v.proj).comp hp.1))).congr
  filter_upwards [hp.1 (((vectorCore L).isOpen_baseSet v.proj).mem_nhds
    ((vectorCore L).mem_baseSet_at v.proj))] with w hw'
  symm
  change tangentCoordChange 𝓘(ℂ,E) w.proj v.proj w.proj
    ((coeff L w.snd).1 • V w.proj + (coeff L w.snd).2 • W w.proj) = _
  have hy : w.proj ∈ (vectorCore (otherLine L)).baseSet v.proj := by
    rw [frame_domain]
    exact hw'
  rw [map_add, frame_apply L v.proj w.proj hw', frame_apply (otherLine L) v.proj w.proj hy]
  rfl

theorem continuous_pair_section {s : X → ℂ} (hs : InCore L.bundleCore s) :
    Continuous fun x ↦ TotalSpace.mk' (ℂ × ℂ) (E := twoLines L) x (s x,0) := by
  refine continuous_iff_continuousAt.mpr fun x ↦
    (FiberBundle.continuousAt_section _ (E := twoLines L) (s := fun t ↦ (s t,0)) x).mpr ?_
  refine (hs x).prodMk ?_
  change ContinuousAt (fun y ↦ (otherLine L).bundleCore.coordChange
    ((otherLine L).indexAt y) ((otherLine L).indexAt x) y 0) x
  simp only [map_zero]
  exact continuousAt_const

end ComplexGeometry.SurfaceIndex
