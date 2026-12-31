module
public import ComplexGeometry.Fibration.BaseChange.PowerChartBranches

/-! # Lift germs over a regular fibre point -/

public noncomputable section
open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open TauCeti.RiemannSurface

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} {q : D → B} {b : B} {A : FibrePowerCharts q b} {U : Opens X} {m : ℕ}
  (H : FibreLiftPowerData E p A U m)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [IsManifold 𝓘(ℂ) ∞ D] [IsManifold 𝓘(ℂ) ∞ B] in
/-- At a zero of the power coordinate, a branch takes its centre as value. -/
theorem FibreLiftPowerData.branch_value_at_zero (x : U) (hz : H.coordinate x = 0)
    (i : ↥(q ⁻¹' {b})) (ζ : {z : ℂ // z ^ m = 1}) : H.branch i ζ x = i.val := by
  rw [H.branch_apply, hz, mul_zero, ← A.center i]
  exact (A.chart i).left_inv (A.mem i)

omit [IsManifold 𝓘(ℂ) ∞ D] [IsManifold 𝓘(ℂ) ∞ B] in
/-- When the power is one, there is exactly one lift germ with a prescribed centre value. -/
theorem FibreLiftPowerData.existsUnique_germ_value (x : U) (hz : H.coordinate x = 0)
    (hm : m = 1) (i : ↥(q ⁻¹' {b})) :
    ∃! t : (holomorphicLiftSheaf E p q).presheaf.stalk x.val,
      TopCat.stalkToFiber (holomorphicLiftPredicate E p q) x.val t = i.val := by
  let oneRoot : {z : ℂ // z ^ m = 1} := ⟨1, by simp⟩
  have heval (j : ↥(q ⁻¹' {b})) (ζ : {z : ℂ // z ^ m = 1}) :
      TopCat.stalkToFiber (holomorphicLiftPredicate E p q) x.val (H.branchGerm x (j,ζ)) = j.val := by
    rw [H.branchGerm_apply, TopCat.stalkToFiber_germ, H.branchSection_val]
    exact H.branch_value_at_zero x hz j ζ
  refine ⟨H.branchGerm x (i,oneRoot), heval i oneRoot, ?_⟩
  intro t ht
  obtain ⟨⟨j,ζ⟩,hj⟩ := H.branchGerm_surjective x t
  have hji : j = i := Subtype.ext ((heval j ζ).symm.trans (hj ▸ ht))
  have hζ : ζ = oneRoot := Subtype.ext (by simpa [hm,oneRoot] using ζ.property)
  subst j
  subst ζ
  exact hj.symm
omit [IsManifold 𝓘(ℂ) ∞ D] [IsManifold 𝓘(ℂ) ∞ B] in
/-- For a simple power coordinate, a base point and centre determine one lift point. -/
theorem FibreLiftPowerData.existsUnique_lift_point (x : U) (hz : H.coordinate x = 0)
    (hm : m = 1) (i : ↥(q ⁻¹' {b})) :
    ∃! y : HolomorphicLiftSpace E p q,
      holomorphicLiftBase E p q y = x.val ∧ holomorphicLiftValue E p q y = i.val := by
  obtain ⟨t,ht,htuniq⟩ := H.existsUnique_germ_value x hz hm i
  refine ⟨⟨x.val,t⟩, ?_, ?_⟩
  · simp only [holomorphicLiftBase_apply, holomorphicLiftValue_apply]
    exact ⟨trivial,ht⟩
  · intro y hy
    have hb : y.base = x.val := (holomorphicLiftBase_apply p q y).symm.trans hy.1
    cases y with
    | mk ybase yg =>
      dsimp at hb
      subst ybase
      congr 1
      apply htuniq
      simpa only [holomorphicLiftValue_apply] using hy.2
end ComplexGeometry
