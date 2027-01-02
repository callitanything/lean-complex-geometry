module

import ComplexGeometry.Surface.Elliptic.LocalProduct.TimeQuotientChart
import ComplexGeometry.Manifold.Flow.Global.OrbitCoordinate
import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Manifold.Flow.Global.TimePeriods
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import ComplexGeometry.Manifold.Flow.Global.FiberFlowAction
import ComplexGeometry.Manifold.Flow.Global.TransitiveFiberFlow

/-!
# A product chart over an open set carrying a section and a period scale
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEntireFiberFlow

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {B D : Type*} [TopologicalSpace B] [NormedAddCommGroup D]
  [NormedSpace ℂ D] [ChartedSpace D B]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ D]
  [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ,D) ∞ B]
  {p : X → B} {V : X → E} {U : Set B} {F : ℂ → X → X} {b : B}
  {σ : B → X} {t : ℂ}
  (e : E ≃ₗ[ℂ] ℂ × D) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,D) ∞ p)
  (hF : IsEntireFiberFlow p V U F) (ho : IsOpen U)
  (hd : ∀ y, p y ∈ U → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,D) p y))
  (hn : ∀ y, p y ∈ U → V y ≠ 0)
  (hc : ∀ c ∈ U, IsPreconnected (p ⁻¹' {c}))

  {C : Type*} [TopologicalSpace C] [ChartedSpace D C]
  {q : B → C} (hq : IsLocalDiffeomorph 𝓘(ℂ,D) 𝓘(ℂ,D) ∞ q) (hi : Injective q)
  (L : Submodule ℤ ℂ) [DiscreteTopology L] {a : B → ℂ}

include e hp hF ho hd hn hc hq hi

theorem exists_productChartOn {W : Set B} (hw : IsOpen W) (hw' : W.Nonempty) (hs : W ⊆ U)
    (hσ : ∀ c ∈ W, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ σ c ∧ p (σ c) = c)
    (ha : ∀ c ∈ W, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ) ∞ a c ∧ a c ≠ 0)
    (hl : ∀ c ∈ W, ∀ t, a c * t ∈ timePeriods p F c ↔ t ∈ L) :
    ∃ e : PartialDiffeomorph 𝓘(ℂ,E) (𝓘(ℂ,D).prod 𝓘(ℂ)) X
      (C × AddAction.orbitRel.Quotient L ℂ) ∞,
      e.source = (q ∘ p) ⁻¹' (q '' W) ∧ e.target = (q '' W) ×ˢ univ ∧
        ∀ x ∈ e.source, (e x).1 = q (p x) := by
  let P := fun y : ℂ × B ↦ F y.1 (σ y.2)
  have hu (c : B) (h : c ∈ W) : p (σ c) ∈ U := by rw [(hσ _ h).2]; exact hs h
  have hπ (s : ℂ) (c : B) (h : c ∈ W) : p (P (s,c)) = c :=
    (hF.projection (hu c h) s).trans (hσ _ h).2
  have hd' (c : B) (h : c ∈ W) := regularFiberAtlas e hp c
    (fun y hy ↦ hd y (hy ▸ hs h))
  refine exists_timeQuotientChart L hq hi hw ha hw' ?_ hπ ?_ ?_
  · rintro ⟨s,c⟩ h
    apply isLocalDiffeomorphAt_orbit_coordinate e hp hF ho (hs h)
      ((hw.eventually_mem h).mono hσ)
    exact hn _ ((hπ s c h).symm ▸ hs h)
  · exact fun c h x hx ↦ hF.transitive (hs h) (hd' c h)
      (fun y hy ↦ hn y (hy ▸ hs h)) (hc _ (hs h)) (hσ c h).2 hx
  · intro c h s t
    rw [← hl c h,mul_inv_cancel_left₀ (ha _ h).2,hF.timePeriods_eq (hs h) (hd' c h)
      (fun y hy ↦ hn y (hy ▸ hs h)) (hc _ (hs h)) (hσ c h).2]
    exact (hF.sub_mem_periods_iff (hu c h)).symm

end ComplexGeometry.IsEntireFiberFlow
