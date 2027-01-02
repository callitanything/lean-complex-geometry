module

import ComplexGeometry.Topology.FiberBundle.Exact.ProductDeformation
import ComplexGeometry.Topology.FiberBundle.LocalProduct.NormalizedProduct
public import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelFiberClasses
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology

/-!
# Cohomology on a contractible product chart
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open TopologicalSpace RationalCohomology

variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
  {p : C(X, B)} {U V : Opens B} {n : ℕ}

/-- The inclusion of a fiber is a homotopy equivalence over a contractible
product chart. -/
theorem FiberProductChart.bijective_pullback_inclusionInTube [ContractibleSpace ↥U]
    (t : FiberProductChart p (U : Set B) F) (a : U) (n : ℕ) :
    Bijective (pullback (inclusionInTube p a) n) := by
  let s := t.normalized a.property
  have hslice : s.slice a = inclusionInTube p a := by
    ext x
    exact t.isNormalized_normalized a.property x
  have hleft : s.coord.comp (inclusionInTube p a) = ContinuousMap.id _ := by
    rw [← hslice]
    ext x
    exact congrArg Subtype.val (s.coord_slice a x)
  have hright : (ContinuousMap.id _).Homotopic ((inclusionInTube p a).comp s.coord) := by
    rw [← hslice]
    exact s.homotopic_slice_coord a
  have h₁ : (pullback s.coord n).comp (pullback (inclusionInTube p a) n) = LinearMap.id := by
    rw [pullback_comp, ← pullback_eq_of_homotopic hright n, pullback_id]
  have h₂ : (pullback (inclusionInTube p a) n).comp (pullback s.coord n) = LinearMap.id := by
    rw [pullback_comp, hleft, pullback_id]
  constructor
  · exact Function.LeftInverse.injective (LinearMap.congr_fun h₁)
  · exact Function.RightInverse.surjective (LinearMap.congr_fun h₂)

/-- Parallelism on an open set gives parallelism after restriction. -/
theorem mem_parallelFiberClasses_restrict (e : V ≤ U)
    (c : parallelFiberClasses p U n) :
    (fun a : V ↦ c.val ⟨a.val, e a.property⟩) ∈ parallelFiberClasses p V n := by
  apply mem_parallelFiberClasses_iff.mpr
  intro a b γ T
  exact (mem_parallelFiberClasses_iff.mp c.property)
    ⟨a.val, e a.property⟩ ⟨b.val, e b.property⟩
    (γ.map (continuous_inclusion e)) T

/-- A product chart allows transport without any assumption on the fiber. -/
theorem FiberProductChart.injective_evaluateFiber [PathConnectedSpace ↥U]
    (t : FiberProductChart p (U : Set B) F) (a : U) (n : ℕ) :
    Injective (evaluateFiber p a n) := by
  intro c d he
  apply Subtype.ext
  funext b
  let γ : Path b a := PathConnectedSpace.somePath b a
  let s := t.normalized b.property
  let L : C(↥unitInterval × ↥(p ⁻¹' {b.val}), X) :=
    ⟨fun z ↦ (s.slice (γ z.1) z.2).val,
      continuous_subtypeVal.comp (s.e.symm.continuous.comp
        (γ.continuous.comp continuous_fst |>.prodMk continuous_snd))⟩
  let T : FiberPathLift p (γ.map continuous_subtypeVal) := {
    lift := L
    start := by
      intro x
      change (s.slice (γ 0) x).val = x.val
      rw [γ.source]
      exact t.isNormalized_normalized b.property x
    bij := fun u ↦ s.bijOn_slice (γ u) }
  have hc := (mem_parallelFiberClasses_iff.mp c.property) b a γ T
  have hd := (mem_parallelFiberClasses_iff.mp d.property) b a γ T
  have ha : c.val a = d.val a := he
  calc
    c.val b = pullback T.last n (c.val a) := hc.symm
    _ = pullback T.last n (d.val a) := congrArg _ ha
    _ = d.val b := hd

end ComplexGeometry
