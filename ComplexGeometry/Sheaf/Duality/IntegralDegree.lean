module

public import ComplexGeometry.Sheaf.Duality.Pairing
import ComplexGeometry.Sheaf.Comparison.ANNS.FormSheaf.Wedge

/-! # Vanishing of the evaluation integral outside the top bidegree -/

public noncomputable section
open ComplexGeometry ComplexGeometry.ANNSComparison TopologicalSpace HolomorphicModule
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.Bidegree
open ANNS.ChapterIII.Bidegree.WithFrame HolBundle HolBundle.Presentation
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.SerreDuality

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable [SigmaCompactSpace M] (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
variable {r : ℕ} (hf : HasLocalFrames N r)

/-- The evaluation integral vanishes when the antiholomorphic degrees do not
add to the complex dimension, in any model coordinates. -/
theorem serreFormIntegral_eq_zero {n q l : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
    (g : Fundamental.Metric (pure E M e)) (hne : q + l ≠ n)
    (v : closedDolbeaultForms (framedBundle E M e N hf).data 0 q)
    (w : closedDolbeaultForms (Dual.bundle (framedBundle E M e N hf).data).data n l) :
    serreFormIntegral g v w = 0 := by
  unfold serreFormIntegral
  dsimp only
  unfold Partners.integrate Hodge.integral
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards [] with x
  let B := Partners.evaluation (framedBundle E M e N hf).data
  obtain ⟨a, ha⟩ := Hodge.inside (Dual.bundle (framedBundle E M e N hf).data).data
    (U := ⊤) (x := x) trivial
  rw [Hodge.value_eq _ _ a ha]
  unfold Hodge.localDensity Hodge.quotient
  have hd : a.val.dim = n :=
    (Atlas.dim_eq a.val.admitted (a.val.source ha)).symm.trans ((pure E M e) x)
  have hv := FormSheaf.wedge_mem B v.val w.val rfl a
  have hv' := Bidegree.WithFrame.evaluate_type hv (a.val.to_domain ha)
  have hz : Bidegree.density a.val.dim
      (Bidegree.evaluate a.val.domain (a.val.e x) ((B.flip.wedge v.val w.val).val a)) = 0 := by
    apply Bidegree.density_zero hv'
    intro he
    apply hne
    have he' := congrArg Prod.snd he
    omega
  rw [hz, zero_div]
  rfl



end ComplexGeometry.SerreDuality
