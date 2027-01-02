module

import ComplexGeometry.Topology.Period.Extension.PeriodPullback
import ComplexGeometry.Analysis.Hypersurface.Path.AnalyticTrace
public import ComplexGeometry.Topology.Period.Cocycle.PeriodPotential
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-!
# Local vanishing of periods on the complement of a closed set

A continuous disk tests a period on the open set if the omitted points
are analytic on the disk and the period vanishes locally at their
images. The disk need not be transverse to the closed set.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

variable {X Y R : Type*} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup R]
  {U : Set X} {L : FirstHomology U →+ R}

@[expose] def LocallyZeroPeriodAt (U : Set X) (L : FirstHomology U →+ R) (x : X) : Prop :=
  ∃ V ∈ 𝓝 x, ∀ z : U, ∀ γ : Path z z, (∀ t, (γ t).val ∈ V) →
    L (hurewicz z (.of (.mk γ))).toAdd = 0

theorem isOpen_locallyZeroPeriodAt (U : Set X) (L : FirstHomology U →+ R) :
    IsOpen {x | LocallyZeroPeriodAt U L x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨V, hV, hzero⟩ := hx
  obtain ⟨W, hWV, hWo, hxW⟩ := _root_.mem_nhds_iff.mp hV
  filter_upwards [hWo.mem_nhds hxW] with y hy
  exact ⟨W, hWo.mem_nhds hy, fun z γ hγ ↦ hzero z γ (fun t ↦ hWV (hγ t))⟩

theorem HasPeriodPotential.zero_of_disk {V : Opens ℂ} (hp : HasPeriodPotential L)
    (hc : Convex ℝ (V : Set ℂ)) {d : ℂ → X} (hd : ContinuousOn d V)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g V) (he : ∀ z ∈ V, d z ∈ U ↔ g z ≠ 0)
    (hs : ∀ z ∈ V, g z = 0 → LocallyZeroPeriodAt U L (d z))
    (j : C(Y, U)) (q : C(Y, ℂ)) (hq : ∀ y, q y ∈ V) (hj : ∀ y, (j y).val = d (q y))
    (y : Y) (a : FundamentalGroup Y y) :
    L (hurewicz (j y) (FundamentalGroup.map j y a)).toAdd = 0 := by
  let W : Opens V := ⟨{z : V | g z.val ≠ 0},
    isOpen_ne_fun hg.continuousOn.domRestrict continuous_const⟩
  have hqW (b : Y) : (⟨q b, hq b⟩ : V) ∈ W :=
    (he (q b) (hq b)).mp (by rw [← hj b]; exact (j b).property)
  let k : C(Y, W) := ⟨fun b ↦ ⟨⟨q b, hq b⟩, hqW b⟩,
    (q.continuous.subtype_mk _).subtype_mk _⟩
  have hdW (z : W) : d z.val.val ∈ U := (he z.val.val z.val.property).mpr z.property
  let f : C(W, U) := ⟨fun z ↦ ⟨d z.val.val, hdW z⟩,
    ((continuousOn_iff_continuous_domRestrict.mp hd).comp
      (continuous_subtypeVal (p := fun z : V ↦ z ∈ W))).subtype_mk _⟩
  have hfj : f.comp k = j := by
    ext b
    exact (hj b).symm
  have hn : ∃ z ∈ (V : Set ℂ), g z ≠ 0 := ⟨q y, hq y, hqW y⟩
  have hvc := hc.isConnected ⟨q y, hq y⟩
  let : ContractibleSpace V := hc.contractibleSpace hvc.nonempty
  let : LocallyPathConnectedSpace V := V.isOpen.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace W := W.isOpen.locallyPathConnectedSpace
  have ht : HasConnectedTrace (W : Set V) :=
    hasConnectedTrace_ne_zero_of_analytic_line V.isOpen hvc hg hn
  have hloc : ∀ z ∉ (W : Set V), ∃ A ∈ 𝓝 z, ∀ w : W, ∀ γ : Path w w,
      (∀ t, (γ t).val ∈ A) →
      L (hurewicz (f w) (.of (.mk (γ.map f.continuous)))).toAdd = 0 := by
    intro z hz
    have hz0 : g z.val = 0 := not_not.mp hz
    obtain ⟨A, hA, htest⟩ := hs z.val z.property hz0
    have hdcont : ContinuousAt (fun w : V ↦ d w.val) z :=
      (continuousOn_iff_continuous_domRestrict.mp hd).continuousAt
    refine ⟨(fun w : V ↦ d w.val) ⁻¹' A, hdcont.preimage_mem_nhds hA, ?_⟩
    intro w γ hγ
    exact htest (f w) (γ.map f.continuous) (fun t ↦ hγ t)
  have hzero := hp.zero_on_trace W.isOpen ht f hloc (k y) (FundamentalGroup.map k y a)
  have hcomp : FundamentalGroup.map (f.comp k) y a =
      FundamentalGroup.map f (k y) (FundamentalGroup.map k y a) :=
    congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.map_comp (p := a.toPath))
  rw [← hcomp] at hzero
  change L (hurewicz ((f.comp k) y) (FundamentalGroup.map (f.comp k) y a)).toAdd = 0 at hzero
  rw [hfj] at hzero
  exact hzero

end ComplexGeometry
