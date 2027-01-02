module

public import ComplexGeometry.Sheaf.Module.RationalExtension.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Sections of the extension in the preferred frames
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RationalExtension

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}

variable {i j : ι} (s : V → ℂ × ℂ)

/-- First coefficient in frame `i`. The second coefficient is frame independent. -/
def first (i : ι) (p : V) : ℂ :=
  (s p).1 + T.entry i (T.indexAt p) p * (s p).2

theorem first_index (p : V) : T.first s (T.indexAt p) p = (s p).1 := by
  rw [first, T.entry_self (T.mem_domain p), zero_mul, add_zero]

theorem first_change {p : V} (hi : p.val ∈ T.domain i) (hj : p.val ∈ T.domain j) :
    T.first s i p = T.first s j p + T.entry i j p * (s p).2 := by
  rw [first, first, ← T.entry_add hi hj (T.mem_domain p)]
  ring

variable (E) in
/-- Regularity is tested in each fixed frame containing the point. -/
def sections (V : Opens X) : Submodule ℂ (V → ℂ × ℂ) where
  carrier := {s | ∀ p : V, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun q ↦ (s q).2) p ∧
    ∀ i, p.val ∈ T.domain i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (T.first s i) p}
  zero_mem' := by
    intro p
    refine ⟨contMDiffAt_const,fun i _ ↦ ?_⟩
    have hz : T.first (0 : V → ℂ × ℂ) i = (fun _ ↦ 0) := by
      funext y
      simp [first]
    rw [hz]
    exact contMDiffAt_const
  add_mem' := by
    intro s t hs ht p
    refine ⟨(hs p).1.add (ht p).1,fun i hi ↦ ?_⟩
    have h : T.first (s+t) i = T.first s i + T.first t i := by
      funext y
      simp [first]
      ring
    rw [h]
    exact ((hs p).2 i hi).add ((ht p).2 i hi)
  smul_mem' := by
    intro c s hs p
    refine ⟨(contMDiffAt_const (c := c)).mul (hs p).1,fun i hi ↦ ?_⟩
    have h : T.first (c • s) i = fun y ↦ c * T.first s i y := by
      funext y
      simp [first]
      ring
    rw [h]
    exact (contMDiffAt_const (c := c)).mul ((hs p).2 i hi)

theorem mem_sections_iff : s ∈ T.sections E V ↔ ∀ p : V, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun q ↦ (s q).2) p ∧
    ∀ i, p.val ∈ T.domain i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (T.first s i) p := Iff.rfl

end ComplexGeometry.RationalExtension
