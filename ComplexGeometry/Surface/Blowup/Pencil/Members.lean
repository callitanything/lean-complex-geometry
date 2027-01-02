module

public import ComplexGeometry.Surface.Blowup.Pencil.Resolution
import ComplexGeometry.Manifold.Derivative.LocalInverseCharts

/-!
# The exceptional section and the two equations of a pencil member
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup.PencilResolution

open Module LineCocycle

open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)

theorem exists_exceptional_section :
    ∃ j : RiemannSphere → PointBlowup e a, ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j ∧
      D.projection ∘ j = id ∧ range j = range (exceptional e a) := by
  have h := D.exceptional_degree_one
  have hd := isLocalDiffeomorph_of_injective_mfderiv
    (D.holomorphic.comp (contMDiff_exceptional e a)) h.2
  let g := D.projection ∘ exceptional e a
  let k := Equiv.ofBijective g h.1
  have hk : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ k.symm := by
    intro y
    obtain ⟨x,rfl⟩ := k.surjective y
    apply (hd x).contMDiffAt_localInverse.congr_of_eventuallyEq
    filter_upwards [(hd x).localInverse_eventuallyEq_right] with z hz
    exact k.injective ((k.apply_symm_apply z).trans hz.symm)
  exact ⟨exceptional e a ∘ k.symm,(contMDiff_exceptional e a).comp hk,
    funext k.apply_symm_apply,k.symm.surjective.range_comp _⟩

theorem exists_member (b : RiemannSphere) :
    ∃ (u : H.sections) (w : (transformLine e a H 1).sections),
      (∀ x, w.val x * (exceptionalSection e a).val x = u.val (blowdown e a x)) ∧
      (∀ x, w.val x = 0 ↔ D.projection x = b) := by
  induction b using OnePoint.rec with
  | infty =>
    exact ⟨t,D.denominator,D.denominator_mul,fun _ ↦
      (pencilMap_eq_infinity_iff D.numerator D.denominator D.free).symm⟩
  | coe c =>
    refine ⟨s - c • t,D.numerator - c • D.denominator,fun x ↦ ?_,fun x ↦ ?_⟩
    · change (D.numerator.val x - c * D.denominator.val x) *
        (exceptionalSection e a).val x = s.val (blowdown e a x) - c * t.val (blowdown e a x)
      rw [sub_mul,mul_assoc,D.numerator_mul,D.denominator_mul]
    · exact sub_eq_zero.trans (pencilMap_eq_coe_iff D.numerator D.denominator D.free c).symm

end ComplexGeometry.PointBlowup.PencilResolution
