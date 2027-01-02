module

import ComplexGeometry.Curve.Trace.RatioForm
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Theorem
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet

/-!
# The simple residue relation for a line bundle on a compact curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti.RiemannSurface

namespace LineCocycle

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {ι : Type*} {L : LineCocycle ℂ B ι}
variable (η : (canonicalLine ℂ B).sections) (v s : L.sections)
variable [CompactSpace B] [T2Space B]

/-- A principal part obtained from a meromorphic function pairs to zero
with every holomorphic differential. The compact curve may be disconnected. -/
theorem sum_section_residues (T : Finset B) (hT : ∀ b, b ∈ T ↔ s.val b = 0)
    (hd : ∀ b ∈ T, sectionDifferential s b 1 ≠ 0) :
    ∑ b ∈ T, η.val b * v.val b / sectionDifferential s b 1 = 0 := by
  have hh : ∀ b ∉ T, (ratioForm η v s).HolomorphicAt b :=
    fun b hb ↦ ratioForm_holomorphicAt η v s (mt (hT b).mpr hb)
  rw [← OneForm.sum_residue_eq_zero_of_forall_notMem T hh]
  exact Finset.sum_congr rfl fun b hb ↦ (ratioForm_residue η v s ((hT b).mp hb) (hd b hb)).symm

/-- Test the principal parts using only the numerator values at the zeros.
A global holomorphic lift imposes the residue relation. -/
theorem sum_eq_zero_of_section_lift (T : Finset B) (hT : ∀ b, b ∈ T ↔ s.val b = 0)
    (hd : ∀ b ∈ T, sectionDifferential s b 1 ≠ 0) (g : B → ℂ)
    (hg : ∃ u : L.sections, ∀ b ∈ T, u.val b = g b) :
    ∑ b ∈ T, η.val b * g b / sectionDifferential s b 1 = 0 := by
  obtain ⟨u,hu⟩ := hg
  rw [← sum_section_residues η u s T hT hd]
  exact Finset.sum_congr rfl fun b hb ↦ by rw [hu b hb]

end LineCocycle

end ComplexGeometry
