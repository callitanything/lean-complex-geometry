module

public import ComplexGeometry.LineBundle.Section.Trivial
public import ComplexGeometry.Manifold.Canonical.Ring.Torsion
import Mathlib.Geometry.Manifold.Complex

/-!
# Sections of a torsion line on a compact connected manifold

The ratio to a nowhere vanishing section is a holomorphic function. For a
torsion line, apply this observation after taking a positive tensor power.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] [PreconnectedSpace M]
  {L : LineCocycle E M ι}

theorem proportional_to_frame (s t : L.sections) (ht : ∀ x, t.val x ≠ 0) :
    ∃ c : ℂ, c • t = s := by
  obtain ⟨c, hc⟩ := ((L.contMDiff_div t ht s).mdifferentiable (by simp)).exists_eq_const_of_compactSpace
  refine ⟨c, ?_⟩
  apply Subtype.ext
  funext x
  have he : s.val x / t.val x = c := congrFun hc x
  change c * t.val x = s.val x
  rw [← he, div_mul_cancel₀ _ (ht x)]

theorem IsTorsion.nowhere_zero (h : L.IsTorsion) {s : L.sections} (hs : s ≠ 0) :
    ∀ x, s.val x ≠ 0 := by
  obtain ⟨d, hd, ⟨t, ht⟩⟩ := h
  let sd : (L.power d).sections := ⟨s.val ^ d, L.pow_mem_power s.property d⟩
  obtain ⟨c, hc⟩ := proportional_to_frame sd t ht
  have he (x : M) : c * t.val x = s.val x ^ d := congrFun (congrArg Subtype.val hc) x
  have hc0 : c ≠ 0 := by
    intro hz
    apply hs
    apply Subtype.ext
    funext x
    exact of_not_not fun hx ↦ pow_ne_zero d hx (by rw [← he, hz, zero_mul])
  intro x hx
  exact mul_ne_zero hc0 (ht x) (by rw [he, hx, zero_pow hd.ne'])

theorem IsTorsion.sections_eq_bot (h : L.IsTorsion) (ht : ¬ L.IsTrivial) :
    L.sections = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro s hs
  by_contra hn
  exact ht ⟨⟨s, hs⟩, h.nowhere_zero (fun he ↦ hn (congrArg Subtype.val he))⟩

variable [Nonempty M]

theorem IsTrivial.finrank_eq_one (h : L.IsTrivial) :
    Module.finrank ℂ L.sections = 1 := by
  obtain ⟨t, ht⟩ := h
  have hn : t ≠ 0 := by
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    exact fun he ↦ ht x (congrFun (congrArg Subtype.val he) x)
  apply (finrank_eq_one_iff_of_ne_zero' _ hn).mpr
  intro s
  exact proportional_to_frame s t ht

open scoped Classical in
theorem IsTorsion.finrank_eq (h : L.IsTorsion) :
    Module.finrank ℂ L.sections = if L.IsTrivial then 1 else 0 := by
  split
  · exact IsTrivial.finrank_eq_one ‹_›
  · rw [h.sections_eq_bot ‹_›, finrank_bot]

end ComplexGeometry.LineCocycle
