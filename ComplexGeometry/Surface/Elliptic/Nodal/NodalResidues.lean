module

public import ComplexGeometry.Surface.Elliptic.Nodal.NodalAdjunction
import ComplexGeometry.Surface.Divisor.Cohomology.CompactCurveCohomology
import ComplexGeometry.Surface.Normalization.Euler
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Cancellation across the two branches over each node
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module holomorphicGerms LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [IsManifold 𝓘(ℂ,E) ∞ X] {i : B → X}
  [FiniteDimensional ℂ E] [T2Space X] {S : Set X} {ι : Type*} {L : LineCocycle E X ι}
  {s : L.sections} (h : IsCurveNormalization E S i) (d : finrank ℂ E = 2)
  (hr : L.IsReducedSection s S) (he : ∀ x, ExtendsEqualValues h.holomorphic x)

namespace IsCurveNormalization

theorem finite_nodalAdjunction_zeros [CompactSpace B] :
    {b | (h.nodalAdjunction d hr he).val b = 0}.Finite := by
  have ha := hr.isAnalyticHypersurface
  apply (h.preimage_finite (h.finite_singular_of_compact_source d ha)).subset
  intro b hb
  refine ⟨h.mem b,fun hreg ↦ ?_⟩
  exact (h.nodalAdjunction_ne_zero_iff d hr he b).mpr
    ((ha.slice_iff_mem_regularLocus d (h.mem b)).mpr hreg) hb

theorem sum_nodal_residues_of_equal (T : Finset B)
    (hT : ∀ b, b ∈ T ↔ (h.nodalAdjunction d hr he).val b = 0)
    (u : B → ℂ) (hu : ∀ b c, i b = i c → u b = u c) :
    ∑ b ∈ T, u b / sectionDifferential (h.nodalAdjunction d hr he) b 1 = 0 := by
  classical
  have hp (b : B) (hb : b ∈ T) := h.nodalAdjunction_partner d hr he ((hT b).mp hb)
  let p (b : B) (hb : b ∈ T) := (hp b hb).exists.choose
  have hm (b : B) (hb : b ∈ T) : i (p b hb) = i b ∧ p b hb ≠ b :=
    (hp b hb).exists.choose_spec
  have ht (b : B) (hb : b ∈ T) : p b hb ∈ T := (hT _).mpr
    (h.nodalAdjunction_eq_zero_of_partner d hr he (hm b hb).1.symm (hm b hb).2.symm)
  refine Finset.sum_involution p ?_ (fun b hb _ ↦ (hm b hb).2) ht ?_
  · intro b hb
    obtain ⟨hc,hn⟩ := hm b hb
    rw [hu (p b hb) b hc,(h.nodalAdjunction_derivatives d hr he hc hn).2,div_neg,neg_add_cancel]
  · intro b hb
    exact (hp (p b hb) (ht b hb)).unique (hm _ (ht b hb))
      ⟨(hm b hb).1.symm,(hm b hb).2.symm⟩

end IsCurveNormalization

end ComplexGeometry
