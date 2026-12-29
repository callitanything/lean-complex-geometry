module

public import ComplexGeometry.LineBundle.Section.Jacobian.Chart
public import ComplexGeometry.Surface.Intersection.Equation.ChartWedge

/-!
# The Jacobian as a global section
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {H : LineCocycle E M ι}
  {x : M} {n : ℕ}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  (k : Basis (Fin 2) ℂ E) (s t : H.sections) (u : (H.power n).sections)

theorem weightedJacobian_mem :
    (fun x ↦ weightedWedge k n (s.val x) (t.val x) (u.val x)
      (sectionDifferential s x) (sectionDifferential t x) (sectionDifferential u x)) ∈
      (H.weightedJacobianLine n).sections := by
  apply (H.weightedJacobianLine n).mem_sections_iff_at_index.mpr
  intro a
  have hs := H.mem_sections_iff_at_index.mp s.property a
  have ht := H.mem_sections_iff_at_index.mp t.property a
  have hu := (H.power n).mem_sections_iff_at_index.mp u.property a
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun _ : M ↦ (n : ℂ)) a := contMDiffAt_const
  apply (((hs.mul (contMDiffAt_chartWedge k ht hu)).sub
    (ht.mul (contMDiffAt_chartWedge k hs hu))).add
    ((hc.mul hu).mul (contMDiffAt_chartWedge k hs ht))).congr_of_eventuallyEq
  filter_upwards [(chartAt E a).open_source.mem_nhds (mem_chart_source E a),
    (H.domain (H.indexAt a)).isOpen.mem_nhds (H.mem_domain a)] with y hy hi
  exact weightedJacobian_coeff k s t u hy hi

/-- The first two rows are the sections of the pencil. The third row
comes from the power, including its weight in the first column. -/
def weightedJacobian : (H.weightedJacobianLine n).sections :=
  ⟨_,weightedJacobian_mem k s t u⟩

theorem weightedJacobian_apply (x : M) :
    (weightedJacobian k s t u).val x =
      weightedWedge k n (s.val x) (t.val x) (u.val x)
      (sectionDifferential s x) (sectionDifferential t x) (sectionDifferential u x) := rfl

theorem weightedJacobian_swap : weightedJacobian k t s u = -weightedJacobian k s t u :=
  Subtype.ext (funext fun _ ↦ weightedWedge_swap _ _ _ _ _ _ _ _)

end ComplexGeometry.LineCocycle
