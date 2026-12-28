module

public import ComplexGeometry.LineBundle.Morphism.Iso

/-!
# Frames, the trivial line and tensor-torsion
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ ν : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (L : LineCocycle E M ι)

theorem mem_hom_trivial_iff {s : M → ℂ} :
    s ∈ ((trivial E M).homLine L).sections ↔ s ∈ L.sections := by
  rw [(trivial E M).mem_hom_iff_at_index L, L.mem_sections_iff_at_index]
  simp [trivial]

/-- Global sections as maps from the trivial line. -/
def sectionsEquivHom : L.sections ≃ₗ[ℂ] (trivial E M).Hom L :=
  LinearEquiv.ofEq _ _ (by
      exact Submodule.ext (fun _ ↦ L.mem_hom_trivial_iff.symm)
  )

/-- A line is trivial if it has a nowhere vanishing global holomorphic section. -/
def IsTrivial : Prop := ∃ t : L.sections, ∀ x, t.val x ≠ 0

/-- A line is torsion if one of its positive powers has a frame. -/
def IsTorsion : Prop := ∃ n : ℕ, 0 < n ∧ (L.power n).IsTrivial

theorem isTrivial_iff_iso : L.IsTrivial ↔ Nonempty ((trivial E M).Iso L) := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨⟨⟨t.val, L.mem_hom_trivial_iff.mpr t.property⟩, ht⟩⟩
  · rintro ⟨e⟩
    exact ⟨⟨e.hom.val, L.mem_hom_trivial_iff.mp e.hom.property⟩, e.ne_zero⟩

theorem isTrivial_trivial (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] :
    (trivial E M).IsTrivial := by
  refine ⟨⟨1, ?_⟩, ?_⟩
  · apply (mem_trivial_sections_iff (E := E) (M := M)).mpr
    exact contMDiff_const
  · intro x
    exact one_ne_zero

variable {L} {K : LineCocycle E M κ}

theorem Iso.isTrivial_iff (e : L.Iso K) : L.IsTrivial ↔ K.IsTrivial := by
  rw [isTrivial_iff_iso, isTrivial_iff_iso]
  constructor
  · rintro ⟨f⟩
    exact ⟨f.trans e⟩
  · rintro ⟨f⟩
    exact ⟨f.trans e.symm⟩

theorem isTrivial_power (h : L.IsTrivial) (m : ℤ) : (L.power m).IsTrivial := by
  obtain ⟨t, ht⟩ := h
  refine ⟨⟨t.val ^ m, L.zpow_mem_power t.property ht m⟩, ?_⟩
  intro x
  exact zpow_ne_zero m (ht x)

theorem isTrivial_zero : (L.power 0).IsTrivial := by
  refine ⟨⟨1, ?_⟩, ?_⟩
  · apply L.power_zero_mem_iff.mpr
    exact contMDiff_const
  · intro x
    exact one_ne_zero

theorem isTrivial_homLine_iff : (L.homLine K).IsTrivial ↔ Nonempty (L.Iso K) := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨⟨t, ht⟩⟩
  · rintro ⟨e⟩
    exact ⟨e.hom, e.ne_zero⟩

end ComplexGeometry.LineCocycle
