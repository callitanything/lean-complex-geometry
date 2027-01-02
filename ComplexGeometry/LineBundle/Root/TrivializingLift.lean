module

import ComplexGeometry.LineBundle.Root.Lift
import ComplexGeometry.LineBundle.Section.Compact
import ComplexGeometry.Manifold.Extension.RootRegularity
import Mathlib.Analysis.Complex.Polynomial.Basic
public import ComplexGeometry.LineBundle.Root.Basic
public import ComplexGeometry.LineBundle.Section.Trivial
import ComplexGeometry.LineBundle.Tensor.Local

/-!
# Lifts of holomorphic maps from compact connected manifolds
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry.LineCocycle.Root

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}

variable {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℂ, F) ∞ X]
  [CompactSpace X] [ConnectedSpace X] {f : X → M}
  (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f)

/-- A lift exists exactly when the pulled back line admits a frame.
Only the source of the map is required to be compact. -/
theorem exists_continuous_lift_iff (s : (L.power n).sections)
    (hn : 0 < n) (hs : ∀ x, s.val x ≠ 0) :
    (∃ u : X → L.Root s hn hs, Continuous u ∧ base ∘ u = f) ↔
      (L.pullback hf).IsTrivial := by
  constructor
  · rintro ⟨u, hu, he⟩
    let t : (L.pullback hf).sections := ⟨fun x ↦ (u x).value, by
      apply (L.pullback hf).mem_sections_iff_at_index.mpr
      intro x
      let i := L.indexAt (f x)
      have hbase (y : X) : (u y).base = f y := congrFun he y
      have hi : (u x).base ∈ L.domain i := by rw [hbase]; exact L.mem_domain (f x)
      have hh : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ (fun y ↦ coord i (u y)) x := by
        apply contMDiffAt_of_pow hn ((continuousAt_coord hi).comp hu.continuousAt)
          (coord_ne_zero (u x) hi)
        have hpow : (fun y ↦ coord i (u y) ^ n) =
            (fun y ↦ (L.power n).coeff s.val i (f y)) := by
          funext y
          rw [coord_pow, hbase]
        change ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ (fun y ↦ coord i (u y) ^ n) x
        rw [hpow]
        exact ((s.property i).contMDiffAt ((L.domain i).isOpen.mem_nhds (by
          exact L.mem_domain (f x)))).comp x (hf x)
      have heq : (L.pullback hf).coeff (fun y ↦ (u y).value) i =
          (fun y ↦ coord i (u y)) := by
        funext y
        simp only [LineCocycle.coeff, LineCocycle.pullback, coord, hbase, Function.comp_apply]
      change ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ ((L.pullback hf).coeff (fun y ↦ (u y).value) i) x
      rw [heq]
      exact hh⟩
    exact ⟨t, fun x ↦ value_ne_zero (u x)⟩
  · rintro ⟨t, ht⟩
    let v : ((L.pullback hf).power n).sections := ⟨s.val ∘ f, by
      simpa only [← LineCocycle.pullback_power] using ((L.power n).pullback_mem hf s.property)⟩
    let w : ((L.pullback hf).power n).sections := ⟨t.val ^ n, (L.pullback hf).pow_mem_power t.property n⟩
    have hw : ∀ x, w.val x ≠ 0 := fun x ↦ pow_ne_zero n (ht x)
    obtain ⟨d, hd⟩ := LineCocycle.proportional_to_frame v w hw
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq d hn
    let t' : (L.pullback hf).sections := c • t
    have heq : ∀ x, t'.val x ^ n = s.val (f x) := by
      intro x
      have he := congrFun (congrArg Subtype.val hd) x
      change d * t.val x ^ n = s.val (f x) at he
      change (c * t.val x) ^ n = s.val (f x)
      simpa [mul_pow, hc] using he
    exact ⟨lift hf t' heq, continuous_lift hf t' heq, rfl⟩

end ComplexGeometry.LineCocycle.Root
